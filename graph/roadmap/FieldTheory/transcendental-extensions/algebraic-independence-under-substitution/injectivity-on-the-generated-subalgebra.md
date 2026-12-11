# Preserving independence by an injection on the generated subalgebra

Let $A$ and $B$ be commutative algebras over a commutative ring $R$ with identity. Suppose $(x_i)_{i\in I}$ is algebraically independent in $A$ over $R$, and let $f:A\to B$ be an $R$-algebra homomorphism. If the restriction of $f$ to the subalgebra $R[x_i\mid i\in I]$ is injective, then $(f(x_i))_{i\in I}$ is algebraically independent in $B$ over $R$. Injectivity on the subalgebra means it separates any two distinct polynomial expressions **as elements of that subalgebra**; it need not be injective on all of $A$.

## Sources

- Malte Beecken, Johannes Mittmann and Nitin Saxena, [*Algebraic Independence and Blackbox Identity Testing*](https://arxiv.org/pdf/1102.2789v1), arXiv:1102.2789v1 (14 February 2011), Definition 11 and Theorem 12, pp. 7–8, direction from injectivity on the generated algebra to preservation of transcendence degree for finite families of polynomials over a field. The pinned implication concerns an independent family in arbitrary commutative algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgebraicIndependent.map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L87 "AlgebraicIndependent.map").
