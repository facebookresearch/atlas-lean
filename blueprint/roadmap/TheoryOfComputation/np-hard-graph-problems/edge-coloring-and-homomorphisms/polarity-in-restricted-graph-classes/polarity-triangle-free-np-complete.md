# POLARITY OF TRIANGLE-FREE GRAPHS is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a triangle-free simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether its vertex set can be split into a part inducing a complete multipartite graph and a part inducing a disjoint union of cliques.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP](polarity-triangle-free-mem-np.md), and [SAT reduces to POLARITY ON TRIANGLE-FREE GRAPHS](sat-dec-poly-many-one-red-polarity-trian.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POLARITY OF TRIANGLE-FREE GRAPHS as a decision problem](polarity-triangle-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP](polarity-triangle-free-mem-np.md)
- [SAT reduces to POLARITY ON TRIANGLE-FREE GRAPHS](sat-dec-poly-many-one-red-polarity-trian.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Churchley and J. Huang, "On the polarity and monopolarity of graphs", Journal of Graph Theory 76 (2014), 138-148, doi:10.1002/jgt.21755 (abstract: "we prove that recognizing polarity or monopolarity remains NP-complete for triangle-free graphs").
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "triangle-free" (gc_371), problem Polarity: NP-complete, with the reference to Churchley and Huang.
