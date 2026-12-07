# GENERALIZED HYPERTREE WIDTH AT MOST 3 is NP-complete

The decision problem GENERALIZED HYPERTREE WIDTH AT MOST 3 belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED HYPERTREE WIDTH AT MOST 3 belongs to NP](generalized-hypertree-width-three-mem-np.md), and [SAT reduces to GENERALIZED HYPERTREE WIDTH AT MOST 3](sat-dec-poly-many-one-red-generalized-hy.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GENERALIZED HYPERTREE WIDTH AT MOST 3 as a decision problem](generalized-hypertree-width-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED HYPERTREE WIDTH AT MOST 3 belongs to NP](generalized-hypertree-width-three-mem-np.md)
- [SAT reduces to GENERALIZED HYPERTREE WIDTH AT MOST 3](sat-dec-poly-many-one-red-generalized-hy.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. Gottlob, Z. Miklós and T. Schwentick, "Generalized hypertree decompositions: NP-hardness and tractable variants", Journal of the ACM 56 (2009), no. 6, 1-32, doi:10.1145/1568318.1568320.
- W. Fischl, G. Gottlob and R. Pichler, "General and fractional hypertree decompositions: hard and easy cases", Proceedings of the 37th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2018), 17-32, doi:10.1145/3196959.3196962 (arXiv:1611.01090), Section 1 (the attribution of NP-completeness for `k = 3` to Gottlob, Miklós and Schwentick) and Section 2.3 (Definition 2.3 and the text following Definition 2.5: the definition of generalized hypertree decompositions and their width).
