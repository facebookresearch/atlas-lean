# TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1; chains|∑wᵢCᵢ`) belongs to NP](part-02/two-processor-unit-chains-weighted-compl-2-2.md), and [SAT reduces to TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1; chains|∑wᵢCᵢ`)](part-02/sat-dec-poly-many-one-red-two-processor-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME as a decision problem](two-processor-unit-chains-weighted-compl.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1; chains|∑wᵢCᵢ`) belongs to NP](part-02/two-processor-unit-chains-weighted-compl-2-2.md)
- [SAT reduces to TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1; chains|∑wᵢCᵢ`)](part-02/sat-dec-poly-many-one-red-two-processor-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149 (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1 (the full text was not available to us).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Table 5.3 (`P2|pᵢ = 1; chains|∑wᵢCᵢ`, NP-hard in the strong sense, Timkovsky).
