# TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP](two-processor-no-wait-flow-shop-mean-flo-2-2.md), and [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME as a decision problem](two-processor-no-wait-flow-shop-mean-flo.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP](two-processor-no-wait-flow-shop-mean-flo-2-2.md)
- [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242 (comment: with a bound `K` on the sum of the completion times in place of the deadline, the problem is NP-complete in the strong sense for `m` arbitrary, and open for fixed `m ≥ 2`).
- H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research 28 (1984), 1-16, doi:10.1007/BF01919082 (`F2|no-wait|∑ Cⱼ` is NP-hard in the strong sense).
