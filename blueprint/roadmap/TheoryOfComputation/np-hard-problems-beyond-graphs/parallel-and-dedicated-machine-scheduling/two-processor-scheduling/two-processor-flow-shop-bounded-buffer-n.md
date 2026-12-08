# TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER is NP-complete

The decision problem TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP](two-processor-flow-shop-bounded-buffer-m.md), and [SAT reduces to TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER](sat-dec-poly-many-one-red-two-processor-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER as a decision problem](two-processor-flow-shop-bounded-buffer-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP](two-processor-flow-shop-bounded-buffer-m.md)
- [SAT reduces to TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER](sat-dec-poly-many-one-red-two-processor-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS17] TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER (with the definitions of [SS1], [SS14] and [SS15]).
- C. H. Papadimitriou and P. C. Kanellakis, "Flowshop scheduling with limited temporary storage", Journal of the ACM 27 (1980), 533-549, doi:10.1145/322203.322213.
