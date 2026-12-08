# PATH GRAPH COMPLETION is NP-complete

The decision problem PATH GRAPH COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH GRAPH COMPLETION belongs to NP](path-graph-completion-mem-np.md), and [SAT reduces to PATH GRAPH COMPLETION](sat-dec-poly-many-one-red-path-graph-com.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH GRAPH COMPLETION as a decision problem](path-graph-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATH GRAPH COMPLETION belongs to NP](path-graph-completion-mem-np.md)
- [SAT reduces to PATH GRAPH COMPLETION](sat-dec-poly-many-one-red-path-graph-com.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT36] PATH GRAPH COMPLETION, p. 199 (reference: [Gavril, 1977b], listed in Garey and Johnson's bibliography as F. Gavril, private communication; transformation from INTERVAL GRAPH COMPLETION).
