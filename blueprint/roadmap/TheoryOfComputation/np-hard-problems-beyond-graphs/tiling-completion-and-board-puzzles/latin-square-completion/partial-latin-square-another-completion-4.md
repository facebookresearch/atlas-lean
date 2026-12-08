# ANOTHER COMPLETION OF A PARTIAL LATIN SQUARE is NP-complete

The decision problem ANOTHER COMPLETION OF A PARTIAL LATIN SQUARE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP](partial-latin-square-another-completion-4-2.md), and [SAT reduces to PARTIAL LATIN SQUARE: ANOTHER COMPLETION](sat-dec-poly-many-one-red-partial-latin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ANOTHER COMPLETION OF A PARTIAL LATIN SQUARE as a decision problem](partial-latin-square-another-completion-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP](partial-latin-square-another-completion-4-2.md)
- [SAT reduces to PARTIAL LATIN SQUARE: ANOTHER COMPLETION](sat-dec-poly-many-one-red-partial-latin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 397-411, doi:10.1016/0196-6774(83)90019-6, problem [2] PARTIAL LATIN SQUARE EXTENDABILITY, comment.
- C. J. Colbourn, M. J. Colbourn and D. R. Stinson, "The computational complexity of recognizing critical sets", Graph Theory Singapore 1983, Lecture Notes in Mathematics 1073 (1984), 248-253, doi:10.1007/BFb0073124.
