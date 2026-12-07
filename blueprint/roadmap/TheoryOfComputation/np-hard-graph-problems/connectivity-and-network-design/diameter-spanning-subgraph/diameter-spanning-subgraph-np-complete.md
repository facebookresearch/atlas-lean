# DIAMETER SPANNING SUBGRAPH is NP-complete

The DIAMETER SPANNING SUBGRAPH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIAMETER SPANNING SUBGRAPH belongs to NP](diameter-spanning-subgraph-mem-np.md), and [SAT reduces to DIAMETER SPANNING SUBGRAPH](sat-dec-poly-many-one-red-diameter-spann.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIAMETER SPANNING SUBGRAPH as a decision problem](diameter-spanning-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIAMETER SPANNING SUBGRAPH belongs to NP](diameter-spanning-subgraph-mem-np.md)
- [SAT reduces to DIAMETER SPANNING SUBGRAPH](sat-dec-poly-many-one-red-diameter-spann.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MINIMUM DIAMETER SPANNING SUBGRAPH (decision version).
- J. Plesník, "The complexity of designing a network with minimum diameter", Networks 11(1) (1981), 77-85, doi:10.1002/net.3230110110.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND4] BOUNDED DIAMETER SPANNING TREE (the spanning-tree analogue).
