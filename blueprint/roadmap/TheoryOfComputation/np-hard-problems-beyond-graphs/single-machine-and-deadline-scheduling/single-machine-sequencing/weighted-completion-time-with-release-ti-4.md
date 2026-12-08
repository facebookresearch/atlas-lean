# SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

The decision problem SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](part-03/weighted-completion-time-with-release-ti-4-2.md), and [SAT reduces to SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME](part-03/sat-dec-poly-many-one-red-weighted-compl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME as a decision problem](weighted-completion-time-with-release-ti-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](part-03/weighted-completion-time-with-release-ti-4-2.md)
- [SAT reduces to SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME](part-03/sat-dec-poly-many-one-red-weighted-compl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MINIMUM SEQUENCING WITH RELEASE TIMES.
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (`1|rⱼ|∑ Cⱼ` is NP-hard).
