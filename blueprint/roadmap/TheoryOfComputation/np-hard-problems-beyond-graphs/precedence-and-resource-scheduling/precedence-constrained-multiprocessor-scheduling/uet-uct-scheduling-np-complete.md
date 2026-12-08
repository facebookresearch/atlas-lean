# UET-UCT SCHEDULING is NP-complete

The decision problem UET-UCT SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS) belongs to NP](uet-uct-scheduling-mem-np.md), and [SAT reduces to UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS)](sat-dec-poly-many-one-red-uet-uct-schedu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UET-UCT SCHEDULING as a decision problem](uet-uct-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS) belongs to NP](uet-uct-scheduling-mem-np.md)
- [SAT reduces to UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS)](sat-dec-poly-many-one-red-uet-uct-schedu.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. J. Rayward-Smith, "UET scheduling with unit interprocessor communication delays", Discrete Applied Mathematics 18 (1987), 55-71, doi:10.1016/0166-218X(87)90042-4.
- J. A. Hoogeveen, J. K. Lenstra, and B. Veltman, "Three, four, five, six, or the complexity of scheduling with communication delays", Operations Research Letters 16 (1994), 129-137, doi:10.1016/0167-6377(94)90024-8, Theorem 2 (NP-complete already for the bound `4`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING (the problem without communication delays).
