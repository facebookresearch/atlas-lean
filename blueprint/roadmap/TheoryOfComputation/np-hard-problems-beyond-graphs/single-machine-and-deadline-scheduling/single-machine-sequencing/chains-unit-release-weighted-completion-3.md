# SINGLE-MACHINE UNIT JOBS WITH CHAINS AND RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem SINGLE-MACHINE UNIT JOBS WITH CHAINS AND RELEASE DATES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and release dates belongs to NP](part-01/chains-unit-release-weighted-completion-3-2.md), and [SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and release dates](part-01/sat-dec-poly-many-one-red-chains-unit-re.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE UNIT JOBS WITH CHAINS AND RELEASE DATES, WEIGHTED COMPLETION TIME as a decision problem](chains-unit-release-weighted-completion-2-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and release dates belongs to NP](part-01/chains-unit-release-weighted-completion-3-2.md)
- [SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and release dates](part-01/sat-dec-poly-many-one-red-chains-unit-re.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 3 (`1|chain, rⱼ, pⱼ = 1|∑ wⱼCⱼ`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (single machine problems: `1|chains; pᵢ = 1; rᵢ|∑ wᵢCᵢ`, minimal NP-hard in the strong sense, Lenstra and Rinnooy Kan (1980)).
