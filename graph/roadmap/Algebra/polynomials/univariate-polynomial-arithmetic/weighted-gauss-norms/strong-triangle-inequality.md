# The strong triangle inequality for polynomial Gauss values

Let $R$ be a semiring with identity. Suppose $v:R\to\mathbb R$ is nonnegative, sends zero to zero and satisfies $v(x+y)\le\max\{v(x),v(y)\}$ for all $x,y\in R$. For every real $c\ge0$, the support-based Gauss value on $R[X]$ obeys

$$
G_c(p+q)\le\max\{G_c(p),G_c(q)\}\qquad(p,q\in R[X]).
$$

No compatibility of $v$ with multiplication is required here.

For the definition of $G_c$, see [The weighted Gauss value of a polynomial](coefficient-maximum.md).

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, Proposition 2.2.3, p. 15, for the inequality over a non-Archimedean field applied to polynomials. The declaration does not require a coefficient absolute value.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.isNonarchimedean_gaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L171 "Polynomial.isNonarchimedean_gaussNorm").
