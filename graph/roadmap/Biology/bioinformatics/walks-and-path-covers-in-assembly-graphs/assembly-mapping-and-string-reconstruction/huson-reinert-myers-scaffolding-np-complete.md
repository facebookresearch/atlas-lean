# Huson-Reinert-Myers contig scaffolding complexity

Ordering and orienting contigs to satisfy the maximum number of mate-pair constraints is NP-complete; the greedy path-merging algorithm builds scaffolds by merging paths in order of decreasing support.

Let contigs be vertices of a graph whose edges are bundles of mate-pair links, each specifying a relative orientation and an approximate distance between two contigs. A scaffold assigns to each contig an orientation and a position; a link is satisfied if the scaffold respects its orientation and its distance within tolerance.

**Theorem (Huson–Reinert–Myers, 2002).** Under the hypotheses above, deciding whether there is a scaffold satisfying at least a given number of links is NP-complete:

$$
\mathrm{Scaffolding}\in\mathrm{NP},\qquad \mathrm{DirectedHamiltonianPath}\le_p\mathrm{Scaffolding}.
$$

The greedy path-merging heuristic processes edges by decreasing weight and merges the two current scaffold paths when their interleaving is consistent with the links.

## Depends on

None.

## Proof depends on

- [DIRECTED HAMILTONIAN PATH is NP-complete](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/hamiltonian-path-in-directed-graphs/directed-hamiltonian-path-np-complete.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Contig-mate-pair graph with distance and orientation constraints.
2. NP-completeness proof for scaffolding.
3. Greedy path-merging algorithm and its properties.

## Sources

- [D. H. Huson, K. Reinert and E. W. Myers, *The greedy path-merging algorithm for contig scaffolding*, Journal of the ACM (2002)](https://doi.org/10.1145/585265.585267)
