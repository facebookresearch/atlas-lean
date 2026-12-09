# Construction sequences and their width

A construction sequence for a finite simple graph $G=(V,E)$ starts with the singleton partition of $V$ and all unordered pairs of distinct vertices unresolved. Each operation does one of the following:

- **Merge:** replace two distinct current parts by their union, without changing which pairs have been resolved.
- **Resolve:** choose two current parts (possibly the same part). Declare *all still unresolved* pairs with one end in each to be edges, or declare them all to be non-edges. A previously resolved pair keeps its value.

The final partition has one part; all pairs are resolved and the positive pairs are exactly $E$. A sequence is *effective* if each resolve decides at least one new pair. The input consists of the sequence of operations, not a fresh copy of the graph at every step.

At a stage with partition $\mathcal P$ and set $R$ of resolved pairs of either sign, count the parts met by the closed radius-$r$ ball of $v$ in $(V,R)$. The **radius-$r$ width** is the maximum of this count over all vertices and stages. Distances are not measured in the final graph $G$. Construction sequences and [merge sequences](../merge-width.md) correspond with the same widths at every radius.

For logical evaluation, name each part by a unary predicate and keep two binary relations for positively and negatively resolved pairs. Initialize the non-edge relation $N$ with exactly the diagonal pairs $(v,v)$ and leave every off-diagonal pair unresolved; then even a positive resolve on $P\times P$ keeps $E$ irreflexive, and the initialization changes neither Gaifman distances nor widths and adds no operation. In the partitioned-structure representation, a merge takes the union of two part predicates and empties one of them. A resolve fills previously unassigned ordered pairs in a product of two parts with the chosen relation. Applying it in both orientations simulates an undirected resolve. This representation preserves every radius width and changes the length by at most a factor of two.

## Depends on

- [Merge-width and merge sequences](../merge-width.md)

## Proof depends on

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Section 1 (boxed definition), Lemma 3.3, Section 3.2, Definition 5.1 and Lemma 5.2.
