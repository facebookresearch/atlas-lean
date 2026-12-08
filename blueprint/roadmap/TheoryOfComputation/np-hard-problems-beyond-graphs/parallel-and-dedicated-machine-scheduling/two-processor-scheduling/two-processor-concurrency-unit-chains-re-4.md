# TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES is NP-complete

The decision problem TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES (`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`) belongs to NP](two-processor-concurrency-unit-chains-re-4-2.md), and [SAT reduces to TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES (`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`)](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES as a decision problem](two-processor-concurrency-unit-chains-re-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES (`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`) belongs to NP](two-processor-concurrency-unit-chains-re-4-2.md)
- [SAT reduces to TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES (`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`)](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, S. Knust, D. Roper and Y. Zinder, "Scheduling UET task systems with concurrency on two parallel identical processors", Mathematical Methods of Operations Research 52 (2000), 369-387, doi:10.1007/s001860000089 (the full text was not available to us).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Table 11.5 (`MPT2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`, NP-hard in the strong sense, Brucker et al.).
