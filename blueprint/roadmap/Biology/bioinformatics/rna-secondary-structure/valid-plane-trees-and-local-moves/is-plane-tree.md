# Edge set of a plane tree with `n` edges

Following Remark 3.1 of the source, a plane
tree with `n` edges is recorded by the pairs `(i, j)` of its edges `e(i, j)`, the half-edges
being labelled `1, …, 2n` counterclockwise from the root. `IsPlaneTree n S` says that `S` is
a noncrossing perfect matching of `{1, …, 2n}`:

* every pair `(i, j) ∈ S` has `1 ≤ i < j ≤ 2n`;
* every `k` with `1 ≤ k ≤ 2n` is an entry of a pair of `S`;
* two pairs of `S` that share an entry are equal;
* no pairs `(i, j)` and `(i', j')` of `S` have `i < i' < j < j'`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Section 2 and Remark 3.1.
