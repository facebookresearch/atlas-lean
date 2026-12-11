# Complete Tree

An **`n,k`-complete perfect phylogeny tree** on the characters `C` (`n = |C|`) with states
`Fin k = {0, …, k - 1}`: a rooted tree whose vertex set `Vertex C k` consists of the root and
one vertex `v(c,i)` for each character–state pair `(c, i)` with `i ≠ 0`, where `v(c,i)` is the
head of the unique edge labelled `(c, i)`. It is given by the parent map of the non-root
vertices; `reachesRoot` says that following parents from any vertex reaches the root, so the
parent map has no cycle and the graph is a tree rooted at the root. Every label `(c, i)`,
`i ≠ 0`, appears on exactly one edge, the one entering `v(c,i)`.

Degenerate cases: for `k = 1` or `C` empty the tree is the root alone.

## Sources

- M. El-Kebir, G. Satas, L. Oesper and B. J. Raphael, *Multi-state perfect phylogeny mixture deconvolution and applications to cancer sequencing*, arXiv:1604.02605 (2016), Section 2 and Supplementary Definition 6 (the set `T_{n,k}`).
