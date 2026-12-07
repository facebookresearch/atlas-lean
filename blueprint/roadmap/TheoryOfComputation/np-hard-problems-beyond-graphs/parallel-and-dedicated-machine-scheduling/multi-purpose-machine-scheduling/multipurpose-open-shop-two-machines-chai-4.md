# TWO-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP WITH CHAINS, MAKESPAN is NP-complete

The decision problem TWO-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP WITH CHAINS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM2|chains|C_max` belongs to NP](multipurpose-open-shop-two-machines-chai-4-2.md), and [SAT reduces to `OMPM2|chains|C_max`](sat-dec-poly-many-one-red-multipurpose-o-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP WITH CHAINS, MAKESPAN as a decision problem](multipurpose-open-shop-two-machines-chai-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPM2|chains|C_max` belongs to NP](multipurpose-open-shop-two-machines-chai-4-2.md)
- [SAT reduces to `OMPM2|chains|C_max`](sat-dec-poly-many-one-red-multipurpose-o-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Shop problems with multipurpose machines" (`OMPM2|chains|C_max`, minimal NP-hard in the strong sense, credited to V. S. Tanaev, Y. N. Sotskov, and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*, Kluwer (1994), doi:10.1007/978-94-011-1192-8, which was not available; their two-machine open shop `O2|chains|C_max` is the case `μ_j = {M_j}`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop model).
