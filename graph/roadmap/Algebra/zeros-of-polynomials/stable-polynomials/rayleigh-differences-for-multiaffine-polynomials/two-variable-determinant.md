# A determinant test for real stability in two variables

Let $a,b,c,d\in\mathbb R$, not all zero, and put $f(x,y)=a+bx+cy+dxy$. Its Rayleigh difference in the two distinct variables is constant:

$$\Delta_{12}(f)=bc-ad=-\det\!\begin{pmatrix}a&c\\ b&d\end{pmatrix}.$$

Thus $f$ is real stable if and only if $bc-ad\ge0$. In particular the case $bc=ad$ is included for a nonzero $f$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Real stable polynomials](../is-real-stable.md)
- [Rayleigh difference of a polynomial](rayleigh-difference.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Rayleigh differences after separating one variable](rayleigh-difference-in-the-remaining-variables.md)
- [The Rayleigh difference criterion for real stability](all-real-points.md)

## Expansion

- The identity $\Delta_{12}(f)=\Delta_{21}(f)=bc-ad$, where $bc-ad$ is the negative of the coefficient determinant (Brändén, Example 5.7, v4, p. 10).
- Nonnegativity of $\Delta_{11}(f)$ and $\Delta_{22}(f)$ at every point of $\mathbb R^2$.

## Related results

- [Stable polynomials](../is-stable.md)

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* 216 (2007). Locators refer to [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4), the version read: §5, Theorem 5.6 and Example 5.7, pp. 9–10.
