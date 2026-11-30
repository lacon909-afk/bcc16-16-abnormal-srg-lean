import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A witness for BCC16.16 (DM329) using McKay and Spence's graph catalogue. -/

namespace BCC1616Independent

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def masks : Array Nat := #[
  65534, 16711933, 121453827, 25883298371, 37720856195, 48060715459,
  30875886635, 54906087475, 4754403877, 12105003289, 8155353173, 52294967437,
  66605877045, 27264551877, 6148984233, 37402709593, 24185281038, 2051883802,
  43957557302, 21242258630, 14189601878, 36906238374, 56022434138, 16193241770,
  40281156356, 61277361420, 11185474572, 23963527568, 11478672224, 40014695520,
  43546994320, 21955712656, 20028937568, 52992160360, 49564694728, 27437340848]

private def adjacent (i j : Fin 36) : Bool :=
  Nat.testBit masks[i.val]! j.val

private theorem adjacent_symm : ∀ i j, adjacent i j = adjacent j i := by decide +kernel

private theorem adjacent_irrefl : ∀ i, adjacent i i = false := by decide +kernel

/-- The graph stored on row 1781 of McKay and Spence's `sr361566.g6.gz` list. -/
def graph : SimpleGraph (Fin 36) where
  Adj i j := adjacent i j = true
  symm i j h := (adjacent_symm j i).trans h
  loopless i h := Bool.false_ne_true ((adjacent_irrefl i).symm.trans h)

instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (adjacent i j = true))

private theorem degree_check : ∀ i, graph.degree i = 15 := by decide +kernel

private theorem intersection_check :
    ∀ i j, i ≠ j → Fintype.card (graph.commonNeighbors i j) = 6 := by decide +kernel

theorem regular : graph.IsSRGWith 36 15 6 6 where
  card := by decide
  regular := degree_check
  of_adj i j h := intersection_check i j (graph.ne_of_adj h)
  of_not_adj i j h _ := intersection_check i j h

private theorem connected_of_two_steps (G : SimpleGraph (Fin 36))
    (h : ∀ v, v = 0 ∨ ∃ w, G.Adj 0 w ∧ G.Adj w v) : G.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨0, ?_⟩
  intro v
  rcases h v with hv | ⟨w, hleft, hright⟩
  · subst v
    exact ⟨SimpleGraph.Walk.nil⟩
  · exact hleft.reachable.trans hright.reachable

theorem connected : graph.Connected := by
  apply connected_of_two_steps
  decide +kernel

theorem complement_connected : graphᶜ.Connected := by
  apply connected_of_two_steps
  decide +kernel

private theorem witness_check : ∀ w : Fin 36,
    (graph.Adj 13 w ∧ graph.Adj 26 w) ↔ (graph.Adj 13 w ∧ graph.Adj 18 w) := by
  decide +kernel

theorem abnormal : ∃ x y z : Fin 36, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ¬ graph.Adj x y ∧ ¬ graph.Adj x z ∧ graph.Adj y z ∧
    graph.commonNeighbors x y = graph.commonNeighbors x z := by
  refine ⟨13, 26, 18, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  ext w
  exact witness_check w

/-- The original existence question holds even with these specified parameters
and with both the graph and its complement connected. -/
theorem answer : ∃ G : SimpleGraph (Fin 36), ∃ _ : DecidableRel G.Adj,
    G.IsSRGWith 36 15 6 6 ∧ G.Connected ∧ Gᶜ.Connected ∧
    ∃ x y z : Fin 36, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬G.Adj x y ∧ ¬G.Adj x z ∧ G.Adj y z ∧ G.commonNeighbors x y = G.commonNeighbors x z :=
  ⟨graph, inferInstance, regular, connected, complement_connected, abnormal⟩

end BCC1616Independent

#print axioms BCC1616Independent.answer
