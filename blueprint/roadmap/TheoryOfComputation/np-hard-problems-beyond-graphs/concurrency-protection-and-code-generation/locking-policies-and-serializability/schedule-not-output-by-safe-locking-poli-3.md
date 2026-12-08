# SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY is NP-complete

The decision problem SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY belongs to NP](schedule-not-output-by-safe-locking-poli-3-2.md), and [SAT reduces to SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY](sat-dec-poly-many-one-red-schedule-not-o.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY as a decision problem](schedule-not-output-by-safe-locking-poli-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY belongs to NP](schedule-not-output-by-safe-locking-poli-3-2.md)
- [SAT reduces to SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY](sat-dec-poly-many-one-red-schedule-not-o.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Yannakakis, "Serializability by locking", J. ACM 31(2) (1984), 227-244, doi:10.1145/62.322425 (Section 2: the model; Section 5: locking policies, Corollaries 2 and 3, Theorem 6 and Corollary 4: "It is NP-complete to test whether a schedule cannot be produced by any SSR-safe locking policy").
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, comments to problem [6] UNSAFE LOCKING POLICY.
