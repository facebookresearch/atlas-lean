# CLIQUE GRAPH (clique graph recognition) is NP-complete

The CLIQUE GRAPH (clique graph recognition) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE GRAPH (clique graph recognition) belongs to NP](part-03/clique-graph-recognition-mem-np.md), and [SAT reduces to CLIQUE GRAPH (clique graph recognition)](part-03/sat-dec-poly-many-one-red-clique-graph-r.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE GRAPH (clique graph recognition) as a decision problem](clique-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE GRAPH (clique graph recognition) belongs to NP](part-03/clique-graph-recognition-mem-np.md)
- [SAT reduces to CLIQUE GRAPH (clique graph recognition)](part-03/sat-dec-poly-many-one-red-clique-graph-r.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Alcón, L. Faria, C. M. H. de Figueiredo and M. Gutierrez, "The complexity of clique graph recognition", Theoretical Computer Science 410(21-23) (2009), 2072-2083, doi:10.1016/j.tcs.2009.01.018.
