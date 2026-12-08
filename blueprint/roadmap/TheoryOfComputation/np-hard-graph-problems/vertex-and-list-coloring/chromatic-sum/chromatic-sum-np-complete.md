# CHROMATIC SUM is NP-complete

The decision problem CHROMATIC SUM belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC SUM belongs to NP](chromatic-sum-mem-np.md), and [SAT reduces to CHROMATIC SUM](sat-dec-poly-many-one-red-chromatic-sum.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHROMATIC SUM as a decision problem](chromatic-sum-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC SUM belongs to NP](chromatic-sum-mem-np.md)
- [SAT reduces to CHROMATIC SUM](sat-dec-poly-many-one-red-chromatic-sum.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Kubicka and A. J. Schwenk, "An introduction to chromatic sums", Proceedings of the 17th ACM Annual Computer Science Conference (1989), 39-45, doi:10.1145/75427.75430.
- D. Marx, "A short proof of the NP-completeness of minimum sum interval coloring", Operations Research Letters 33(4) (2005), 382-384, doi:10.1016/j.orl.2004.07.006.
