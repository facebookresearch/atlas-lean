# Negative triangle in a weighted tripartite graph

For edge-weight matrices `A`, `B`,
and `C` indexed by `I × K`, `K × J`, and `I × J` with entries in `ℤ ∪ {⊤}` (where `⊤`
marks an absent edge), `IsNegativeTriangle A B C i j k` holds exactly when the three edges
selected by `(i, j, k)` form a negative three-edge cycle, that is, when
`A i k + B k j + C i j < 0`. An entry of `⊤` makes the sum `⊤` and rules out the triangle.
No finiteness or size assumptions on `I`, `J`, `K` are needed.

V. Vassilevska Williams and R. Williams, *Subcubic Equivalences Between Path, Matrix, and
Triangle Problems*, Journal of the ACM 65(5), 2018.
