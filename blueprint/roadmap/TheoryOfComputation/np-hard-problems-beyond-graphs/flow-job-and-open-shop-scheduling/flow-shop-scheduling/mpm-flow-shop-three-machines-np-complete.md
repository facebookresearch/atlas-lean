# THREE-MACHINE MULTI-PURPOSE MACHINE FLOW SHOP is NP-complete

The decision problem THREE-MACHINE MULTI-PURPOSE MACHINE FLOW SHOP belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`) belongs to NP](mpm-flow-shop-three-machines-mem-np.md), and [SAT reduces to MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`)](sat-dec-poly-many-one-red-mpm-flow-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE MULTI-PURPOSE MACHINE FLOW SHOP as a decision problem](mpm-flow-shop-three-machines-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`) belongs to NP](mpm-flow-shop-three-machines-mem-np.md)
- [SAT reduces to MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`)](sat-dec-poly-many-one-red-mpm-flow-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling", Mathematics of Operations Research 1 (1976), 117-129, doi:10.1287/moor.1.2.117 (the three-machine flow shop `F3||C_max`, of which this problem is a generalization).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (the MPM flow shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (shop problems with multipurpose machines: `FMPM3||C_max`, minimal NP-hard in the strong sense, Garey et al. (1976)).
