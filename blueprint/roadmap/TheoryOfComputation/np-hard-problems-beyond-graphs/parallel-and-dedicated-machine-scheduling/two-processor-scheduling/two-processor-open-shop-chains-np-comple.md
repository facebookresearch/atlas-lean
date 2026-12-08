# TWO-PROCESSOR OPEN-SHOP SCHEDULING WITH CHAINS is NP-complete

The decision problem TWO-PROCESSOR OPEN-SHOP SCHEDULING WITH CHAINS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP `O2|chains|C_max` belongs to NP](two-processor-open-shop-chains-mem-np.md), and [SAT reduces to OPEN SHOP `O2|chains|C_max`](sat-dec-poly-many-one-red-two-processor-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR OPEN-SHOP SCHEDULING WITH CHAINS as a decision problem](two-processor-open-shop-chains-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP `O2|chains|C_max` belongs to NP](two-processor-open-shop-chains-mem-np.md)
- [SAT reduces to OPEN SHOP `O2|chains|C_max`](sat-dec-poly-many-one-red-two-processor-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*, Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994), doi:10.1007/978-94-011-1192-8 (not available here); recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems without preemption" (University of Osnabrück, http://www.mathematik.uni-osnabrueck.de/research/OR/class/), problem `O2|chains|C_max`, credited to Tanaev et al. (1994).
