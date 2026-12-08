# UNIT-TIME OPEN SHOP WITH SYMMETRIC TRANSPORTATION DELAYS is NP-complete

The decision problem UNIT-TIME OPEN SHOP WITH SYMMETRIC TRANSPORTATION DELAYS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max` belongs to NP](unit-open-shop-symmetric-transportation-4-2.md), and [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max`](sat-dec-poly-many-one-red-unit-open-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME OPEN SHOP WITH SYMMETRIC TRANSPORTATION DELAYS as a decision problem](unit-open-shop-symmetric-transportation-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max` belongs to NP](unit-open-shop-symmetric-transportation-4-2.md)
- [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max`](sat-dec-poly-many-one-red-unit-open-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. J. Rayward-Smith and D. Rebaine, "Open shop scheduling with delays", RAIRO Informatique théorique et Applications 26 (1992), 439-447, doi:10.1051/ita/1992260504391, Section 2, problem OmDU and Theorem 2 ("OmDU is NP-complete even if the delays are symmetric").
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with transportation delays" (University of Osnabrück, http://www.mathematik.uni-osnabrueck.de/research/OR/class/), problem `O|p_ij=1;t_kl=t_lk|C_max`, minimal strongly NP-hard, credited to Rayward-Smith and Rebaine (1992).
