# NO-WAIT FLOW-SHOP SCHEDULING is NP-complete

The decision problem NO-WAIT FLOW-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NO-WAIT FLOW-SHOP SCHEDULING belongs to NP](no-wait-flow-shop-scheduling-mem-np.md), and [SAT reduces to NO-WAIT FLOW-SHOP SCHEDULING](sat-dec-poly-many-one-red-no-wait-flow-s-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NO-WAIT FLOW-SHOP SCHEDULING as a decision problem](no-wait-flow-shop-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NO-WAIT FLOW-SHOP SCHEDULING belongs to NP](no-wait-flow-shop-scheduling-mem-np.md)
- [SAT reduces to NO-WAIT FLOW-SHOP SCHEDULING](sat-dec-poly-many-one-red-no-wait-flow-s-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING (with the definitions of [SS1], [SS14] and [SS15]).
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.
- C. H. Papadimitriou and P. C. Kanellakis, "Flowshop scheduling with limited temporary storage", Journal of the ACM 27 (1980), 533-549, doi:10.1145/322203.322213 (already for `m = 4` processors).
