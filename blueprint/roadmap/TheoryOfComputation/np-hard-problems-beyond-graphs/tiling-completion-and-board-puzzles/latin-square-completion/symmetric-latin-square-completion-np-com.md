# SYMMETRIC LATIN SQUARE COMPLETION is NP-complete

The decision problem SYMMETRIC LATIN SQUARE COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SYMMETRIC LATIN SQUARE COMPLETION belongs to NP](symmetric-latin-square-completion-mem-np.md), and [SAT reduces to SYMMETRIC LATIN SQUARE COMPLETION](sat-dec-poly-many-one-red-symmetric-lati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SYMMETRIC LATIN SQUARE COMPLETION as a decision problem](symmetric-latin-square-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SYMMETRIC LATIN SQUARE COMPLETION belongs to NP](symmetric-latin-square-completion-mem-np.md)
- [SAT reduces to SYMMETRIC LATIN SQUARE COMPLETION](sat-dec-poly-many-one-red-symmetric-lati.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. J. Colbourn, "Embedding partial Steiner triple systems is NP-complete", Journal of Combinatorial Theory, Series A 35 (1983), 100-105, doi:10.1016/0097-3165(83)90031-6 (abstract: "In so doing, it is proved that deciding whether a partial commutative quasigroup can be completed to a commutative quasigroup is NP-complete"; the full text was not available to us).
