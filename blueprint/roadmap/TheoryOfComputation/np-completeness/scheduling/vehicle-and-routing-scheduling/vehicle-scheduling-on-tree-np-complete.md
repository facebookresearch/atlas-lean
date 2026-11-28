# VEHICLE SCHEDULING ON TREE is NP-complete

The following holds: the decision problem VEHICLE SCHEDULING ON TREE belongs to the class NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VEHICLE SCHEDULING ON TREE belongs to NP](vehicle-scheduling-on-tree-mem-np.md), and [SAT reduces to VEHICLE SCHEDULING ON TREE](sat-dec-poly-many-one-red-vehicle-schedu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [VEHICLE SCHEDULING ON TREE as a decision problem](vehicle-scheduling-on-tree-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [VEHICLE SCHEDULING ON TREE belongs to NP](vehicle-scheduling-on-tree-mem-np.md)
- [SAT reduces to VEHICLE SCHEDULING ON TREE](sat-dec-poly-many-one-red-vehicle-schedu.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM VEHICLE SCHEDULING ON TREE.
- Y. Karuno, H. Nagamochi and T. Ibaraki, "Vehicle scheduling on a tree with release and handling times", Proc. 4th ISAAC, Lecture Notes in Computer Science 762 (1993), 486-495, doi:10.1007/3-540-57568-5_280.
- H. Nagamochi, K. Mochizuki and T. Ibaraki, "Complexity of the single vehicle scheduling problem on graphs", *INFOR* 35(4) (1997), 256-276, doi:10.1080/03155986.1997.11732334.
