# ALL OR NOTHING is NP-complete

The ALL OR NOTHING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ALL OR NOTHING belongs to NP](all-or-nothing-mem-np.md), and [SAT reduces to ALL OR NOTHING](sat-dec-poly-many-one-red-all-or-nothing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ALL OR NOTHING as a decision problem](all-or-nothing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ALL OR NOTHING belongs to NP](all-or-nothing-mem-np.md)
- [SAT reduces to ALL OR NOTHING](sat-dec-poly-many-one-red-all-or-nothing.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Eua-anant, P. Apinyanon, T. Jirachaisri, N. Ruangsuksriwong and S. Ruangwises, "NP-Completeness Proofs of All or Nothing, Water Walk, and Remembered Length Using the T-Metacell Framework", arXiv:2510.21938 (2025), Section 2.1.
