# The support is closed under multiplication by ring elements when two is a unit

Let $R$ be a commutative ring with identity in which $2=1+1$ is a unit, and let $P$ be a proper preordering of $R$. If $a\in P\cap(-P)$, then for every $x\in R$,

$$xa\in P\cap(-P).$$

Here $a$, not the arbitrary multiplier $x$, is assumed to lie in the support. There is no hypothesis that $P$ is sign-spanning.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Proposition 1.2.4, p. 8, proves that the support is an ideal when $2$ is invertible, even for a preorder not assumed proper. The pinned statement is the absorption assertion for a proper preordering.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsPreordering.mul_mem_support_of_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Basic.lean#L60 "Subsemiring.IsPreordering.mul_mem_support_of_right").
