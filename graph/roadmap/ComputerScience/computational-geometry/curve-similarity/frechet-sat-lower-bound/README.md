# Fréchet distance under the CNF-SAT hypothesis

Under SETH′, no algorithm running in $O(n^{2-\delta})$ time for a fixed $\delta>0$ can always approximate the Fréchet distance of two planar polygonal curves within a factor of $1.001$. Here $n$ is the larger vertex count. The result holds for either continuous traversals with pauses or discrete traversals allowing both walkers to advance simultaneously. SETH′ excludes a fixed exponential saving over exhaustive search for unbounded-width CNF-SAT, up to polynomial factors in the numbers of variables and clauses.

## Idea

Split the variables of a formula in half. Each curve lists all assignments to one half; each assignment contributes one vertex per clause in addition to its starting point. The control points let a satisfying pair walk through matching clauses within distance one. Conversely, even a continuous traversal of width $1.001$ must select two assignments that together satisfy every clause. This gap allows an approximation algorithm, not just an exact one, to decide satisfiability.

## Statements

- [Lower bound for a 1.001-approximation of Fréchet distance](approximation-lower-bound.md)
- [Lower bound for exact Fréchet distance](exact-lower-bound.md). Exact computation is the factor-1 special case.
- [The CNF-SAT hypothesis SETH′](cnf-sat-hypothesis.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)
- [Continuous Fréchet distance is at most discrete Fréchet distance](continuous-at-most-discrete.md)
- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [Vertex pairs at distance at most one in the SAT curves](unit-vertex-pairs.md)
- [A short discrete traversal forces a satisfying assignment](discrete-soundness.md)
- [A satisfying assignment gives a width-one discrete traversal](satisfying-traversal.md)
- [Close points on two assignment gadgets](close-gadget-points.md)
- [Following the same clause through a continuous traversal](clause-synchronization.md)
- [A short continuous traversal forces a satisfying assignment](continuous-soundness.md)
- [The CNF-SAT gap reduction to Fréchet distance](cnf-sat-gap-reduction.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version, arXiv:1404.1448v2](https://arxiv.org/abs/1404.1448v2), abstract, §1 and §§3.1–3.2.
