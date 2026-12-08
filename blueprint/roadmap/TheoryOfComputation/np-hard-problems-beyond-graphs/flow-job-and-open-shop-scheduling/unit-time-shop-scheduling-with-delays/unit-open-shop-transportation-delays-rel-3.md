# TWO-MACHINE UNIT-TIME OPEN SHOP WITH DELAYS AND RELEASE DATES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME OPEN SHOP WITH DELAYS AND RELEASE DATES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP](unit-open-shop-transportation-delays-rel-3-2.md), and [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i`](sat-dec-poly-many-one-red-unit-open-shop-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME OPEN SHOP WITH DELAYS AND RELEASE DATES, TOTAL COMPLETION TIME as a decision problem](unit-open-shop-transportation-delays-rel-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP](unit-open-shop-transportation-delays-rel-3-2.md)
- [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i`](sat-dec-poly-many-one-red-unit-open-shop-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, T. C. E. Cheng, S. Knust and N. V. Shakhlevich, "Complexity results for flow-shop and open-shop scheduling problems with transportation delays", Annals of Operations Research 129 (2004), 81-106, doi:10.1023/B:ANOR.0000030683.64615.c8.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `o_tra` (open-shop problems with transportation delays), Universität Osnabrück (last update 2006).
