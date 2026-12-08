# DEFECTIVE SUPERCONCENTRATOR is NP-complete

The DEFECTIVE SUPERCONCENTRATOR decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEFECTIVE SUPERCONCENTRATOR belongs to NP](defective-superconcentrator-mem-np.md), and [SAT reduces to DEFECTIVE SUPERCONCENTRATOR](sat-dec-poly-many-one-red-defective-supe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEFECTIVE SUPERCONCENTRATOR as a decision problem](defective-superconcentrator-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEFECTIVE SUPERCONCENTRATOR belongs to NP](defective-superconcentrator-mem-np.md)
- [SAT reduces to DEFECTIVE SUPERCONCENTRATOR](sat-dec-poly-many-one-red-defective-supe.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(1) (1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem DEFECTIVE SUPERCONCENTRATOR.
- M. Blum, R. M. Karp, O. Vornberger, C. H. Papadimitriou and M. Yannakakis, "The complexity of testing whether a graph is a superconcentrator", Information Processing Letters 13(4-5) (1981), 164-167, doi:10.1016/0020-0190(81)90050-8.
