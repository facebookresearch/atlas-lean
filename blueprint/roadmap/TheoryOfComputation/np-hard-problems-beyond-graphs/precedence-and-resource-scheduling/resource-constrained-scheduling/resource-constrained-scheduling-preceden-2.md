# TWO-PROCESSOR ONE-RESOURCE SCHEDULING WITH PRECEDENCE AND ALL-OR-NOTHING REQUIREMENTS is NP-complete

The decision problem TWO-PROCESSOR ONE-RESOURCE SCHEDULING WITH PRECEDENCE AND ALL-OR-NOTHING REQUIREMENTS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every requirement `0` or `B_1` belongs to NP](resource-constrained-scheduling-preceden-2-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every requirement `0` or `B_1`](sat-dec-poly-many-one-red-resource-const-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR ONE-RESOURCE SCHEDULING WITH PRECEDENCE AND ALL-OR-NOTHING REQUIREMENTS as a decision problem](resource-constrained-scheduling-preceden.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every requirement `0` or `B_1` belongs to NP](resource-constrained-scheduling-preceden-2-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every requirement `0` or `B_1`](sat-dec-poly-many-one-red-resource-const-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS10] RESOURCE CONSTRAINED SCHEDULING, p. 239, comment: "If each resource requirement is restricted to be either 0 or B_i, the problem is NP-complete for m = 2, r = 1, and < arbitrary [Ullman, 1976]".
- J. D. Ullman, "Complexity of sequencing problems", in E. G. Coffman, Jr. (ed.), *Computer and Job/Shop Scheduling Theory*, John Wiley & Sons, New York (1976), 139-164.
