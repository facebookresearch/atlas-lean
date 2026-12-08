# THREE-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP is NP-complete

The decision problem THREE-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max) belongs to NP](mpm-open-shop-three-machines-mem-np.md), and [SAT reduces to MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max)](sat-dec-poly-many-one-red-mpm-open-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP as a decision problem](mpm-open-shop-three-machines-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max) belongs to NP](mpm-open-shop-three-machines-mem-np.md)
- [SAT reduces to MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max)](sat-dec-poly-many-one-red-mpm-open-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING, comment: remains NP-complete if `m = 3`; T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23 (1976), 665-679, doi:10.1145/321978.321985; P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 10 (the MPM open-shop model); P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `OMPM3||C_max` as minimal NP-hard (in the ordinary sense), citing Gonzalez and Sahni (1976).
