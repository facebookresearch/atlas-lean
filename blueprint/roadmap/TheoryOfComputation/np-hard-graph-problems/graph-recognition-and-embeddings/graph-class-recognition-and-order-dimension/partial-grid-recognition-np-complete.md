# PARTIAL GRID GRAPH RECOGNITION is NP-complete

The decision problem PARTIAL GRID GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL GRID GRAPH RECOGNITION belongs to NP](part-02/partial-grid-recognition-mem-np.md), and [SAT reduces to PARTIAL GRID GRAPH RECOGNITION](part-02/sat-dec-poly-many-one-red-partial-grid-r.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partial Grid Recognition Dec](partial-grid-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL GRID GRAPH RECOGNITION belongs to NP](part-02/partial-grid-recognition-mem-np.md)
- [SAT reduces to PARTIAL GRID GRAPH RECOGNITION](part-02/sat-dec-poly-many-one-red-partial-grid-r.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. P. de Sá, G. D. da Fonseca, R. C. S. Machado and C. M. H. de Figueiredo, "Complexity dichotomy on partial grid recognition", Theoretical Computer Science 412 (2011), 2370-2379, doi:10.1016/j.tcs.2011.01.018.
- S. N. Bhatt and S. S. Cosmadakis, "The complexity of minimizing wire lengths in VLSI layouts", Information Processing Letters 25 (1987), 263-267, doi:10.1016/0020-0190(87)90173-6.
- ISGCI (https://www.graphclasses.org/classes/gc_440.html), problem "Recognition" on partial grid graphs: NP-complete.
