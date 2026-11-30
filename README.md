# BCC16.16 的一个异常强正则图

Peter J. Cameron 和 Paul H. Fisher 在 1997 年提出 BCC16.16（DM329），询问是否存在异常强正则图。这里从 McKay 与 Spence 的 36 点强正则图目录中找出一个肯定实例。图的参数为 `(36, 15, 6, 6)`。取顶点 `(x, y, z) = (13, 26, 18)`，`x` 与 `y`、`z` 均不相邻，`y` 与 `z` 相邻，`N(x) ∩ N(y) = N(x) ∩ N(z) = {2, 11, 20, 27, 28, 33}`。 [原会议题组第 8 页](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/prob16.ps)，[2001 年汇编第 36 页](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=36)，[期刊正式版](https://doi.org/10.1016/S0012-365X(99)90151-6)

图与补图均连通。Lean 同时验证这两个条件、强正则参数和三点见证。

- [中文论文](BCC1616.pdf) · [XeLaTeX 源码](BCC1616.tex)
- [Lean 源码](BCC1616.lean)

## 复现 Lean 验证与论文

在已配置 Lean 和 Mathlib `v4.21.0` 的 Lake 项目内执行以下命令，把源文件路径换成实际位置。数学定理兼用 Mathlib 的 `SimpleGraph.IsSRGWith` 与公共邻点集合定义，有限检查使用 `decide +kernel`。

```sh
lake env lean --trust=0 -DwarningAsError=true BCC1616.lean
```

主定理与 Lean 输出如下。

```text
'BCC1616Independent.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

严格编译使用 Lean 4.21.0，编译器提交 `6741444a63ee`。

在论文源码所在目录，可用 XeLaTeX 和 TeX Live 的 CTeX、Fandol 字体编译中文稿。

```sh
xelatex -interaction=nonstopmode -halt-on-error BCC1616.tex
xelatex -interaction=nonstopmode -halt-on-error BCC1616.tex
```

## 图的来源与独立复核

证书使用原目录 `sr361566.g6.gz` 解压后第 1781 行，第一行编号为 1，图中顶点编号从 0 开始。McKay 与 Spence 在 2001 年发表完备性结果，并在第 3 节把这批图的枚举追溯到 Spence 1995 年的工作。压缩文件的 SHA-256 为 `9a29eb3abe0e669c576bef81889f64fb71efd1ed6002d9c7588e15bcb13ea316`，仅图记录字节（去掉行尾换行）的 SHA-256 为 `fd89ba51bcb620c5959d584f3ceb82c6f63a8c1b8988528277bf40386cd91734`。 [McKay 图目录](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)，[原始图文件](https://users.cecs.anu.edu.au/~bdm/data/sr361566.g6.gz)，[McKay 与 Spence 的分类论文](https://users.cecs.anu.edu.au/~bdm/papers/spence_bdm2.pdf)

将目录文件放入当前目录后，以下 Python 3.10+ 代码可从图记录打印 Lean 使用的 36 个位掩码，并单独验证图的参数和见证。按 graph6 的定义，边位顺序为 `(0,1), (0,2), (1,2), (0,3), …`。

```python
from gzip import open as gzip_open
from hashlib import sha256
from itertools import islice

with gzip_open("sr361566.g6.gz", "rb") as catalog:
    row = next(islice(catalog, 1780, 1781)).rstrip(b"\r\n")

assert sha256(row).hexdigest() == "fd89ba51bcb620c5959d584f3ceb82c6f63a8c1b8988528277bf40386cd91734"
n = row[0] - 63
assert n == 36
mask = [0] * n
edge_bits = ((byte - 63) >> bit & 1 for byte in row[1:] for bit in range(5, -1, -1))
for j in range(1, n):
    for i in range(j):
        if next(edge_bits):
            mask[i] |= 1 << j
            mask[j] |= 1 << i

assert all(m.bit_count() == 15 for m in mask)
assert all((mask[i] & mask[j]).bit_count() == 6 for j in range(n) for i in range(j))
assert not (mask[13] >> 26 & 1) and not (mask[13] >> 18 & 1)
assert mask[26] >> 18 & 1
common = mask[13] & mask[26]
assert common == mask[13] & mask[18]
assert [i for i in range(n) if common >> i & 1] == [2, 11, 20, 27, 28, 33]
print(mask)
```

## 文献检索范围

- 原题仅问存在性，附注中 `λ ≥ μ` 是必要条件。Cameron 的个人 BCC 题目页也采用这一条件，截至 2026 年 11 月 30 日未附上此题的解项。检索 BCC17、BCC18、BCC19 和 BCC22 的公开题集全文，未发现题号或术语的后续记录。 [Cameron 的原题全文](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html)，[历届题集](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/oldbcc.html)，[BCC19](https://maths.qmul.ac.uk/~pjc/bcc/bccp19.pdf)，[BCC22](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/prob22.pdf)
- 检索 BCC20 与 BCC21 的书目、可索引文本和公开题摘，未发现与 BCC16.16 的直接交叉引用。已查阅的公开内容不涵盖这两期的完整期刊正文。 [BCC20](https://doi.org/10.1016/j.disc.2007.07.021)，[BCC21](https://doi.org/10.1016/j.disc.2009.04.016)
- OpenCitations 对正式题组卷号的两条引用分别讨论 DM333 的对称构形染色与 DM332 的 SOMA 问题。引用同卷的若干边染色与群连通性论文讨论 BCC16.15（DM328）。 [OpenCitations DOI 反向索引](https://opencitations.net/index/coci/api/v1/citations/10.1016%2FS0012-365X%2899%2990151-6)，[Erskine 等](https://oro.open.ac.uk/75716/14/75716VOR.pdf#page=11)，[Arhin](https://doi.org/10.1016/j.disc.2008.09.050)，[Mahdian 等](https://webdocs.cs.ualberta.ca/~mreza/research/keedwell.pdf)
- 以题名、题号 `BCC16.16`、`DM329`、提问人和公共邻点条件检索公开网页、arXiv 与可访问的 GitHub 元数据，未找到同一问题的公开答案。GitHub 匿名代码搜索受到访问限制，目录实例本身的公开历史可追溯到原分类工作。
