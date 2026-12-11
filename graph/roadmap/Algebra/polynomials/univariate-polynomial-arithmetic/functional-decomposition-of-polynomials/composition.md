# Substitution of one univariate polynomial into another

Let $R$ be a unital semiring and $P,Q\in R[X]$. The **composition** $P\circ Q$ is the polynomial obtained by evaluating $P$ at $Q$, with each coefficient sent to its constant polynomial in $R[X]$. Thus, for $P=\sum_i a_iX^i$, the resulting sum is

$$P\circ Q=\sum_i C(a_i)Q^i,$$

where $C(a_i)$ is the constant polynomial with coefficient $a_i$. Coefficients occur on the left; multiplication in $R$ need not commute.

## Sources

- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), arXiv:1004.5433v1, introduction, p. 6, substitution over a field.
- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §1, p. 1, for composition over the complex numbers. Neither source gives the arbitrary-semiring scope of the definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L378 "Polynomial.comp").
