# Ordering of a commutative ring by a prime cone

Let $P$ be a subsemiring of a commutative ring $R$ with identity. Write $-P=\{-x:x\in P\}$ and call $P\cap(-P)$ its **support**. Then $P$ is a **ring ordering** (a prime cone) when

- for each $x\in R$, at least one of $x$ and $-x$ belongs to $P$; and
- $P\cap(-P)$ is a prime ideal of $R$.

The second condition requires a proper ideal, and whenever $xy$ belongs to it at least one of $x,y$ belongs to it. It does not require the support to be zero.

## Related results

- [Maximal proper preorderings of a field](https://github.com/facebookresearch/atlas-lean/blob/5c6b2a42fdac92ef2c880ff8a92d8f00a78a20e2/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/maximal-preorderings.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Definition 3.1.7 and Proposition 3.1.9(a),(c), pp. 60–61, for the description of a prime cone in terms of sign coverage and prime support.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsOrdering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L42 "Subsemiring.IsOrdering").
