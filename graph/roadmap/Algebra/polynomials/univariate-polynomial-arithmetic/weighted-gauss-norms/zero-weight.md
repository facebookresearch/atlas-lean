# Weight zero reads the constant coefficient

Let $R$ be a semiring with identity, and let $v:R\to\mathbb R$ be nonnegative everywhere with $v(0)=0$. If $p=\sum_i a_iX^i\in R[X]$, then the value at weight zero is

$$
G_0(p)=v(a_0).
$$

Here $G_0$ uses $0^0=1$ in its constant term and is defined to be zero on the zero polynomial.

For the definition of $G_c$, see [The weighted Gauss value of a polynomial](coefficient-maximum.md).

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, p. 14, for the nonnegative radius and weighted coefficients; compare §2.3, p. 17, for the radius-zero convention in the field setting. The formula under the weaker semiring hypotheses is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm_zero_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L146 "Polynomial.gaussNorm_zero_right").
