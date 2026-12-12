# Proper preordering of a commutative ring

Let $R$ be a commutative ring with identity and $P$ a subsemiring of $R$: it contains $0$ and $1$ and is closed under addition and multiplication. The subsemiring $P$ is a **proper preordering** when it contains $x^2$ for every $x\in R$ but does not contain $-1$. No condition that either $x$ or $-x$ belong to $P$ is part of this definition.

## Related results

- [Level of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/level.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Definition 1.2.1, p. 7. The source calls the version excluding $-1$ a proper preorder; that is the convention of this article.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsPreordering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L63 "Subsemiring.IsPreordering").
