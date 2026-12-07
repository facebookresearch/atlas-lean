# k-DIR GRAPH RECOGNITION is NP-complete for every fixed k ≥ 2

For every natural number $k \ge 2$, the decision problem k-DIR GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`](part-03/k-dir-graph-recognition-mem-np.md), and [SAT reduces to k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`](part-03/sat-dec-poly-many-one-red-k-dir-graph-re.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [k-DIR GRAPH RECOGNITION as a decision problem](k-dir-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`](part-03/k-dir-graph-recognition-mem-np.md)
- [SAT reduces to k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`](part-03/sat-dec-poly-many-one-red-k-dir-graph-re.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kratochvíl and J. Matoušek, "NP-hardness results for intersection graphs", Commentationes Mathematicae Universitatis Carolinae 30 (1989), no. 4, 761-773, http://dml.cz/dmlcz/106799 (Theorem 1 and Proposition 5).
- J. Kratochvíl, "A special planar satisfiability problem and a consequence of its NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252, doi:10.1016/0166-218X(94)90143-0 (the case $k = 2$).
- J. Kratochvíl and J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial Theory, Series B 62 (1994), 289-315, doi:10.1006/jctb.1994.1071 (membership in NP).
- ISGCI (https://www.graphclasses.org/classes/gc_935.html), problem "Recognition" on 3-DIR graphs: NP-complete.
