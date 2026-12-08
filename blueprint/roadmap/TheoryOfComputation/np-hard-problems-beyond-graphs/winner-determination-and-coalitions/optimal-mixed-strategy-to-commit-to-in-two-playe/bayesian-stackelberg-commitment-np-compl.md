# The threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games is NP-complete

The OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [The threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games belongs to NP](bayesian-stackelberg-commitment-mem-np.md), and [SAT reduces to the threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games](sat-dec-poly-many-one-red-bayesian-stack.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games as a decision problem](bayesian-stackelberg-commitment-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [The threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games belongs to NP](bayesian-stackelberg-commitment-mem-np.md)
- [SAT reduces to the threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian games](sat-dec-poly-many-one-red-bayesian-stack.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", Proceedings of the 7th ACM Conference on Electronic Commerce (EC 2006), 82-90, doi:10.1145/1134707.1134717, Sections 2.1, 3.1, Theorem 7 (NP-hardness), and the linear programs in the proofs of Theorems 2 and 8 (adapted below for membership in NP).
