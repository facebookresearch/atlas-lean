# BANDWIDTH ON CATERPILLARS WITH HAIRS OF LENGTH AT MOST 3 is NP-complete

The decision problem BANDWIDTH ON CATERPILLARS WITH HAIRS OF LENGTH AT MOST 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BANDWIDTH for caterpillars with hairs of length at most 3 belongs to NP](bandwidth-caterpillars-hair-length-three-2-2.md), and [SAT reduces to BANDWIDTH for caterpillars with hairs of length at most 3](sat-dec-poly-many-one-red-bandwidth-cate.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BANDWIDTH ON CATERPILLARS WITH HAIRS OF LENGTH AT MOST 3 as a decision problem](bandwidth-caterpillars-hair-length-three.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BANDWIDTH for caterpillars with hairs of length at most 3 belongs to NP](bandwidth-caterpillars-hair-length-three-2-2.md)
- [SAT reduces to BANDWIDTH for caterpillars with hairs of length at most 3](sat-dec-poly-many-one-red-bandwidth-cate.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Monien, "The bandwidth minimization problem for caterpillars with hair length 3 is NP-complete", SIAM Journal on Algebraic and Discrete Methods 7 (1986), 505-512, doi:10.1137/0607057.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the parent problem).
