# PERMUTATION GENERATION is NP-complete

The decision problem [PERMUTATION GENERATION](permutation-generation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERMUTATION GENERATION belongs to NP](permutation-generation-mem-np.md), and [SAT reduces to PERMUTATION GENERATION](sat-dec-poly-many-one-red-permutation-ge.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Permutation Generation Dec](permutation-generation-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERMUTATION GENERATION belongs to NP](permutation-generation-mem-np.md)
- [SAT reduces to PERMUTATION GENERATION](sat-dec-poly-many-one-red-permutation-ge.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS6] PERMUTATION GENERATION.
- M. R. Garey, D. S. Johnson, G. L. Miller, and C. H. Papadimitriou, "The complexity of coloring circular arcs and chords", SIAM Journal on Algebraic and Discrete Methods 1 (1980), 216-227, doi:10.1137/0601025 (the word problem for products of symmetric groups).
- H. U. Simon, "The word problem for products of symmetric groups", arXiv:2506.13655 (2025), Section 3 (definition and Theorem 3.1, attributed to Garey, Johnson, Miller, and Papadimitriou).
