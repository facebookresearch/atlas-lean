# TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS belongs to NP](two-processor-no-wait-flow-shop-maximum-4-2.md), and [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS](sat-dec-poly-many-one-red-two-processor-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS as a decision problem](two-processor-no-wait-flow-shop-maximum-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS belongs to NP](two-processor-no-wait-flow-shop-maximum-4-2.md)
- [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS](sat-dec-poly-many-one-red-two-processor-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research 28 (1984), 1-16, doi:10.1007/BF01919082 (`F2|no-wait|Lmax` is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Flow-shop problems with no-wait" (`F2|no-wait|Lmax`, minimal NP-hard, credited to Röck 1984).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242 (the deadline version, solvable in polynomial time for `m = 2`, Gilmore and Gomory 1964).
