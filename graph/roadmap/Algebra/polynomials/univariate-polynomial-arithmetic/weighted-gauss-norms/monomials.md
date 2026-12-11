# The Gauss value of a monomial

Let $R$ be a semiring with identity, let $v:R\to\mathbb R$ satisfy $v(0)=0$, and take any real weight $c$. For $r\in R$ and $n\in\mathbb N$, the support-based Gauss value of the monomial is

$$
G_c(rX^n)=v(r)c^n.
$$

This includes zero coefficients as well as exponent zero; $c^0=1$ even when $c=0$.

For the definition of $G_c$, see [The weighted Gauss value of a polynomial](coefficient-maximum.md).

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, p. 14, for the coefficient formula over a valued field. The one-term formula for a zero-preserving function over a semiring, with arbitrary real weight, is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L75 "Polynomial.gaussNorm_monomial").
