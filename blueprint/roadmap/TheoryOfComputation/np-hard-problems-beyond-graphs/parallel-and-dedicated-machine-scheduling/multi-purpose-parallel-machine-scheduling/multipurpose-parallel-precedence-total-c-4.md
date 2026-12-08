# MULTI-PURPOSE PARALLEL MACHINES WITH PRECEDENCE AND UNIT TIMES, TOTAL COMPLETION TIME is NP-complete

The decision problem MULTI-PURPOSE PARALLEL MACHINES WITH PRECEDENCE AND UNIT TIMES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM|prec; pᵢ = 1|∑Cᵢ` belongs to NP](multipurpose-parallel-precedence-total-c-4-2.md), and [SAT reduces to `PMPM|prec; pᵢ = 1|∑Cᵢ`](sat-dec-poly-many-one-red-multipurpose-p-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE PARALLEL MACHINES WITH PRECEDENCE AND UNIT TIMES, TOTAL COMPLETION TIME as a decision problem](multipurpose-parallel-precedence-total-c-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM|prec; pᵢ = 1|∑Cᵢ` belongs to NP](multipurpose-parallel-precedence-total-c-4-2.md)
- [SAT reduces to `PMPM|prec; pᵢ = 1|∑Cᵢ`](sat-dec-poly-many-one-red-multipurpose-p-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines) and Table 5.3 (`P|pᵢ = 1; prec|∑Cᵢ`, NP-hard in the strong sense, Lenstra and Rinnooy Kan).
