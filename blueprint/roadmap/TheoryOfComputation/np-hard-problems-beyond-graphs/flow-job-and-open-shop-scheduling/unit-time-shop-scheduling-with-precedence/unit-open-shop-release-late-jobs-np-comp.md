# UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS is NP-complete

The decision problem UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP](unit-open-shop-release-late-jobs-mem-np.md), and [SAT reduces to OPEN SHOP `O|p_ij=1;r_i|ΣU_i`](sat-dec-poly-many-one-red-unit-open-shop-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS as a decision problem](unit-open-shop-release-late-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP](unit-open-shop-release-late-jobs-mem-np.md)
- [SAT reduces to OPEN SHOP `O|p_ij=1;r_i|ΣU_i`](sat-dec-poly-many-one-red-unit-open-shop-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. A. Kravchenko, "On the complexity of minimizing the number of late jobs in unit time open shop", Discrete Applied Mathematics 100 (2000), 127-132, doi:10.1016/S0166-218X(99)00202-4 (the full text was not available); recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, classes "Open-shop problems without preemption" and "Open-shop problems with transportation delays" (University of Osnabrück, http://www.mathematik.uni-osnabrueck.de/research/OR/class/), problem `O|p_ij=1;r_i|ΣU_i`, credited to Kravchenko (1999).
