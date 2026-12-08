# MINIMUM SUFFICIENT REASON for decision trees is NP-complete

The decision problem MINIMUM SUFFICIENT REASON for decision trees belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM SUFFICIENT REASON for decision trees belongs to NP](minimum-sufficient-reason-decision-trees-4.md), and [SAT reduces to MINIMUM SUFFICIENT REASON for decision trees](sat-dec-poly-many-one-red-minimum-suffic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM SUFFICIENT REASON for decision trees as a decision problem](minimum-sufficient-reason-decision-trees-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM SUFFICIENT REASON for decision trees belongs to NP](minimum-sufficient-reason-decision-trees-4.md)
- [SAT reduces to MINIMUM SUFFICIENT REASON for decision trees](sat-dec-poly-many-one-red-minimum-suffic.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Barceló, M. Monet, J. Pérez and B. Subercaseaux, "Model interpretability through the lens of computational complexity", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), Proposition 6 (1) and Lemma 18; arXiv:2010.12265.
