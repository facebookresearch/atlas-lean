# PRECEDENCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is NP-complete

The decision problem PRECEDENCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SCHEDULING with total completion time (`P|prec;p_i=1|ΣC_i`) belongs to NP](precedence-constrained-scheduling-total-3-2.md), and [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING with total completion time (`P|prec;p_i=1|ΣC_i`)](sat-dec-poly-many-one-red-precedence-con-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRECEDENCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME as a decision problem](precedence-constrained-scheduling-total-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECEDENCE CONSTRAINED SCHEDULING with total completion time (`P|prec;p_i=1|ΣC_i`) belongs to NP](precedence-constrained-scheduling-total-3-2.md)
- [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING with total completion time (`P|prec;p_i=1|ΣC_i`)](sat-dec-poly-many-one-red-precedence-con-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
- R. L. Graham, E. L. Lawler, J. K. Lenstra and A. H. G. Rinnooy Kan, "Optimization and approximation in deterministic sequencing and scheduling: a survey", Annals of Discrete Mathematics 5 (1979), 287-326, doi:10.1016/S0167-5060(08)70356-X, Section 4.2.2 ("`P|prec, p_j=1|ΣC_j` is NP-hard [Lenstra & Rinnooy Kan]").
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, classes "Parallel machine problems" (`P|prec;p_i=1|ΣC_i`, minimal NP-hard in the strong sense, citing Lenstra and Rinnooy Kan 1978).
