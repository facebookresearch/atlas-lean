# GRAPH CONTRACTABILITY is NP-complete

The decision problem GRAPH CONTRACTABILITY belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH CONTRACTABILITY belongs to NP](graph-contractability-mem-np.md), and [SAT reduces to GRAPH CONTRACTABILITY](sat-dec-poly-many-one-red-graph-contract.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH CONTRACTABILITY as a decision problem](graph-contractability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH CONTRACTABILITY belongs to NP](graph-contractability-mem-np.md)
- [SAT reduces to GRAPH CONTRACTABILITY](sat-dec-poly-many-one-red-graph-contract.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT51] GRAPH CONTRACTABILITY (attributed there to R. Statman, unpublished, 1976).
- A. E. Brouwer and H. J. Veldman, "Contractibility and NP-completeness", Journal of Graph Theory 11 (1987), 71-79, doi:10.1002/jgt.3190110111.
