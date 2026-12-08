# Circular OOS solutions are maximum cuts

For an edge list `E` on the vertices
`0, …, n + 2` with weights `w`, and strands `σ`, the realization `circularRealization n σ` is a
solution of the OOS instance `(circularGenome n, cutPoints E)` if and only if the cut
`{x | σ x = true}` has maximum weight: no strands `τ` give a larger total weight of edges `u — v`
with `τ u ≠ τ v`.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7 and its proof.
