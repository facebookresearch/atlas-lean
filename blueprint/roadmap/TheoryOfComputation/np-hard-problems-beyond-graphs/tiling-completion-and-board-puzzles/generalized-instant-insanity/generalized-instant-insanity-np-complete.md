# GENERALIZED INSTANT INSANITY is NP-complete

The decision problem GENERALIZED INSTANT INSANITY belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED INSTANT INSANITY belongs to NP](generalized-instant-insanity-mem-np.md), and [SAT reduces to GENERALIZED INSTANT INSANITY](sat-dec-poly-many-one-red-generalized-in.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GENERALIZED INSTANT INSANITY as a decision problem](generalized-instant-insanity-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED INSTANT INSANITY belongs to NP](generalized-instant-insanity-mem-np.md)
- [SAT reduces to GENERALIZED INSTANT INSANITY](sat-dec-poly-many-one-red-generalized-in.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GP15] GENERALIZED INSTANT INSANITY.
- E. Robertson and I. Munro, "NP-completeness, puzzles and games", Utilitas Mathematica 13 (1978), 99-116.
