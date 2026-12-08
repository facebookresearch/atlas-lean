# THREE-PROCESSOR OPEN-SHOP SCHEDULING is NP-complete

The decision problem THREE-PROCESSOR OPEN-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-PROCESSOR OPEN-SHOP SCHEDULING belongs to NP](three-processor-open-shop-scheduling-mem.md), and [SAT reduces to THREE-PROCESSOR OPEN-SHOP SCHEDULING](sat-dec-poly-many-one-red-three-processo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR OPEN-SHOP SCHEDULING as a decision problem](three-processor-open-shop-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-PROCESSOR OPEN-SHOP SCHEDULING belongs to NP](three-processor-open-shop-scheduling-mem.md)
- [SAT reduces to THREE-PROCESSOR OPEN-SHOP SCHEDULING](sat-dec-poly-many-one-red-three-processo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING, comment: remains NP-complete if `m = 3`.
- T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23 (1976), 665-679, doi:10.1145/321978.321985.
