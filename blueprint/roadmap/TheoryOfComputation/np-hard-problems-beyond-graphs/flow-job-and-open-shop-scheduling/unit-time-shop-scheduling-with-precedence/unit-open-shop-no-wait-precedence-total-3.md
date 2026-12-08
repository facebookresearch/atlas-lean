# UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME is NP-complete

The decision problem UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i belongs to NP](unit-open-shop-no-wait-precedence-total-3-2.md), and [SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i](sat-dec-poly-many-one-red-unit-open-shop-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, TOTAL COMPLETION TIME as a decision problem](unit-open-shop-no-wait-precedence-total-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i belongs to NP](unit-open-shop-no-wait-precedence-total-3-2.md)
- [SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i](sat-dec-poly-many-one-red-unit-open-shop-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables (class "Open-shop problems with no-wait", minimal NP-hard entry `O | p_ij = 1; prec; no-wait | Σ C_i`, NP-hard in the strong sense, credited to Lenstra and Rinnooy Kan (1978)).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26(1) (1978), 22-35, doi:10.1287/opre.26.1.22.
