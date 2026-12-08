# MULTI-PURPOSE MACHINE OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME is NP-complete

The decision problem MULTI-PURPOSE MACHINE OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM|prec; p_ij = 1|ΣC_i` belongs to NP](multipurpose-open-shop-precedence-total-3-2.md), and [SAT reduces to `OMPM|prec; p_ij = 1|ΣC_i`](sat-dec-poly-many-one-red-multipurpose-o-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME as a decision problem](multipurpose-open-shop-precedence-total-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPM|prec; p_ij = 1|ΣC_i` belongs to NP](multipurpose-open-shop-precedence-total-3-2.md)
- [SAT reduces to `OMPM|prec; p_ij = 1|ΣC_i`](sat-dec-poly-many-one-red-multipurpose-o-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5: Chapter 10 (the MPM open-shop model), Section 1.3 (precedence relations) and Table 5.3 (`P|p_i = 1; prec|ΣC_i` is NP-hard in the strong sense, Lenstra and Rinnooy Kan).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `OMPM|prec; p_ij = 1|ΣC_i` as minimal NP-hard in the strong sense with the attribution to Lenstra and Rinnooy Kan (1978).
