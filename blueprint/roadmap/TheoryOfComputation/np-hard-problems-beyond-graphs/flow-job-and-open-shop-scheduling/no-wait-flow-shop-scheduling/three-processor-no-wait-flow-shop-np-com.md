# THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING is NP-complete

The decision problem THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP](three-processor-no-wait-flow-shop-mem-np.md), and [SAT reduces to THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING](sat-dec-poly-many-one-red-three-processo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING as a decision problem](three-processor-no-wait-flow-shop-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP](three-processor-no-wait-flow-shop-mem-np.md)
- [SAT reduces to THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING](sat-dec-poly-many-one-red-three-processo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242 (comment: "Open for fixed `m = 3`").
- H. Röck, "The three-machine no-wait flow shop is NP-complete", Journal of the ACM 31 (1984), 336-345, doi:10.1145/62.65.
