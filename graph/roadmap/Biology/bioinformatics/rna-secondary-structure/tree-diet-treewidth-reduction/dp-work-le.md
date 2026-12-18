# Time bound

If every bag has at most `tw + 1` vertices and every node has at most `Δ`
children, with `1 ≤ Δ`, then the recurrence enumerates at most
`6 * Δ ^ (tw + 2) * 6 ^ tw * (n + 1)` combinations of a cell, an assignment map, a child and a
compatible child coloring.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Theorem 7 (time `O(Δ^{tw+2} · 6^{tw} · n)`) and its proof.
