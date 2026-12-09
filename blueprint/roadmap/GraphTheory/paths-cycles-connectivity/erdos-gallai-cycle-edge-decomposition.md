# Linear Erdős–Gallai cycle and single-edge decomposition, as a statement

This is the statement that there is a real $C>0$ such that for all $n\in\mathbb N$ and every simple graph on $n$ labelled vertices, the edge set has a partition into $k$ pairwise disjoint parts with $k\le Cn$. Each part is either the set of edges of a closed simple cycle in the graph or the singleton of an existing edge. The union is the entire edge set; the parts need not be disjoint in vertices.

This is the Erdős–Gallai cycle decomposition conjecture, which Bucić and Montgomery (2024) state as "Any n-vertex graph can be decomposed into O(n) cycles and edges" (their Conjecture 1), writing that "In the 1960's, Erdős and Gallai conjectured" it. Conlon, Fox and Sudakov (2014) showed that $O(n\log\log n)$ cycles and edges suffice, and Bucić and Montgomery (2024, Theorem 2) improved this to $O(n\log^\star n)$. A proof of the linear bound has been claimed in an OpenAI preprint, "A linear cycle-and-edge decomposition of every graph" (September 24, 2026). The maintainers checked the cited formal development independently: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ErdosGallai.MainStatement` (theorem name `OAI.ErdosGallai.erdos_gallai`) in the challenge file [lean/ComparatorChallenges/CycleDecomposition.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleDecomposition.lean#L27-L32), whose configuration permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/181.md)
- M. Bucić and R. Montgomery, *Towards the Erdős–Gallai cycle decomposition conjecture*, Adv. Math. 437 (2024), 109434, <https://doi.org/10.1016/j.aim.2023.109434>: abstract, Conjecture 1 and Theorem 2; read in the authors' copy.
- D. Conlon, J. Fox and B. Sudakov, *Cycle packing*, Random Structures Algorithms 45 (2014), 608–626, <https://doi.org/10.1002/rsa.20574>: abstract (the $O(n\log\log n)$ bound).
- OpenAI, *A linear cycle-and-edge decomposition of every graph*, September 24, 2026, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-linear-cycle-and-edge-decomposition-of-every-graph-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
