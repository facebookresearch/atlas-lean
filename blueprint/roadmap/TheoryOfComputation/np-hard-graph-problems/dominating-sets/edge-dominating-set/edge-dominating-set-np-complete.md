# EDGE DOMINATING SET is NP-complete

The EDGE DOMINATING SET decision problem belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE DOMINATING SET belongs to NP](edge-dominating-set-mem-np.md), and [SAT reduces to EDGE DOMINATING SET](sat-dec-poly-many-one-red-edge-dominatin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The EDGE DOMINATING SET decision problem](edge-dominating-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE DOMINATING SET belongs to NP](edge-dominating-set-mem-np.md)
- [SAT reduces to EDGE DOMINATING SET](sat-dec-poly-many-one-red-edge-dominatin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EDGE DOMINATING SET; Mihalis Yannakakis and Fănică Gavril, "Edge dominating sets in graphs" (1980).
