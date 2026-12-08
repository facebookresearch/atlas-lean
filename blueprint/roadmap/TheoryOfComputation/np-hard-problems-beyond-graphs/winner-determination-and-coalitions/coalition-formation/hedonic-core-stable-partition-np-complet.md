# CORE STABLE PARTITION IN HEDONIC GAMES is NP-complete

The decision problem CORE STABLE PARTITION IN HEDONIC GAMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding) belongs to NP](hedonic-core-stable-partition-mem-np.md), and [SAT reduces to CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding)](sat-dec-poly-many-one-red-hedonic-core-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CORE STABLE PARTITION IN HEDONIC GAMES as a decision problem](hedonic-core-stable-partition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding) belongs to NP](hedonic-core-stable-partition-mem-np.md)
- [SAT reduces to CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding)](sat-dec-poly-many-one-red-hedonic-core-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Ballester, "NP-completeness in hedonic games", Games and Economic Behavior 49 (2004), 1-30, doi:10.1016/j.geb.2003.10.003.
- G. J. Woeginger, "Core stability in hedonic coalition formation", SOFSEM 2013, Lecture Notes in Computer Science 7741, 33-50, doi:10.1007/978-3-642-35843-2_4 (Definition 2.1 and Theorem 3.2, restating Ballester's result under the individually rational encoding).
