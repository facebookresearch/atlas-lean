# Scaling and exchange-capacity routes to submodular minimization

Two combinatorial routes to submodular function minimization stand beside Schrijver's distance-label algorithm, and neither is recorded in the Atlas yet.

- **Iwata–Fleischer–Fujishige scaling.** Combinatorial scaling with augmenting paths gives a weakly polynomial algorithm on a relaxed base polyhedron, which element-fixing and contraction reductions turn into a strongly polynomial one, with no dependence on the magnitude of the function.
- **Cunningham's exchange capacity and augmenting-path framework.** For a base $b$ associated with a linear ordering, and $u$ preceding $v$ in that ordering, the swap $b + \alpha(\chi^{v} - \chi^{u})$ stays in the base polyhedron up to the exchange capacity $\tilde c(b, u, v) = \min\{f(S) - b(S) : v \in S,\ u \notin S\}$; pushing flow along shortest augmenting paths in the union exchange digraph gives a pseudopolynomial algorithm for integer-valued functions.

Neither source was readable from the workspace in which this page was written, so nothing above is stated with locators and nothing is attributed to a page or theorem number. Whoever has access should replace this page with pages that carry the statements and their locators.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)

## Proof depends on

The proof is not broken down here.

## Expansion

Write the scaling algorithm and the exchange-capacity framework as their own statements, each from its source: S. Iwata, L. Fleischer and S. Fujishige, "A combinatorial strongly polynomial algorithm for minimizing submodular functions", *Journal of the ACM* 48 (2001), 761-777, <https://doi.org/10.1145/502090.502096>; and W. H. Cunningham, "On submodular function minimization", *Combinatorica* 5 (1985), 185-192, <https://doi.org/10.1007/BF02579361>.

## Sources

- S. Iwata, L. Fleischer and S. Fujishige, "A combinatorial strongly polynomial algorithm for minimizing submodular functions", *Journal of the ACM* 48 (2001), 761-777, <https://doi.org/10.1145/502090.502096>. (Not consulted.)
- W. H. Cunningham, "On submodular function minimization", *Combinatorica* 5 (1985), 185-192, <https://doi.org/10.1007/BF02579361>. (Not consulted.)
