# Kececioglu-Myers combinatorial complexity of DNA fragment assembly

Shotgun fragment assembly, formalized as choosing orientations and a layout of reads that maximize total overlap subject to an error tolerance, is NP-complete, already for the orientation subproblem.

Let $f_1,\dots,f_m$ be fragment strings that may come from either strand, fix an error rate $\varepsilon\in[0,1)$, and call a layout a choice of orientation and offset for each fragment such that overlapping fragments agree up to a fraction $\varepsilon$ of differences with a consensus. The weight of a layout is the total length of its pairwise overlaps.

**Theorem (Kececioglu–Myers, 1995).** Under the hypotheses above, deciding whether there is a layout of weight at least a given bound is NP-complete, and so is deciding whether fragments admit orientations achieving a given total weight of consistently oriented overlaps:

$$
\mathrm{Layout}\ \text{and}\ \mathrm{Orientation}\ \text{are NP-complete},\qquad \mathrm{DirectedHamiltonianPath}\le_p\mathrm{Layout}.
$$

Orientation is a maximum-weight cut problem on the overlap graph; the paper also gives algorithms with performance guarantees for the subproblems.

## Depends on

None.

## Proof depends on

- [DIRECTED HAMILTONIAN PATH is NP-complete](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/hamiltonian-path-in-directed-graphs/directed-hamiltonian-path-np-complete.md)
- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Overlap graph with orientations and the layout problem with errors.
2. NP-completeness of orientation and layout via reductions from max-cut and Hamiltonian path.
3. Approximation/exact algorithms for the subproblems.

## Sources

- [J. D. Kececioglu and E. W. Myers, *Combinatorial algorithms for DNA sequence assembly*, Algorithmica (1995)](https://doi.org/10.1007/bf01188580)
