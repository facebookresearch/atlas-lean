# TWO-STAGE HYBRID FLOW SHOP is NP-complete

The decision problem TWO-STAGE HYBRID FLOW SHOP belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-STAGE HYBRID FLOW SHOP belongs to NP](two-stage-hybrid-flow-shop-mem-np.md), and [SAT reduces to TWO-STAGE HYBRID FLOW SHOP](sat-dec-poly-many-one-red-two-stage-hybr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-STAGE HYBRID FLOW SHOP as a decision problem](two-stage-hybrid-flow-shop-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-STAGE HYBRID FLOW SHOP belongs to NP](two-stage-hybrid-flow-shop-mem-np.md)
- [SAT reduces to TWO-STAGE HYBRID FLOW SHOP](sat-dec-poly-many-one-red-two-stage-hybr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. N. D. Gupta, "Two-stage, hybrid flowshop scheduling problem", Journal of the Operational Research Society 39 (1988), 359-364, doi:10.1057/jors.1988.63 (the model; NP-completeness of the two-stage problem with identical parallel machines at each stage).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP12] PARTITION (NP-hardness of the restriction stated here, by the reduction in the module docstring).
