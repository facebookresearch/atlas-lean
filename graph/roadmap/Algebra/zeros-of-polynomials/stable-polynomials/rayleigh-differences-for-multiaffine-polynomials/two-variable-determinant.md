# A determinant test for real stability in two variables

Let $a,b,c,d\in\mathbb R$, not all zero, and put $f(x,y)=a+bx+cy+dxy$. Its Rayleigh difference in the two distinct variables is constant:

$$\Delta_{12}(f)=bc-ad=-\det\!\begin{pmatrix}a&c\\ b&d\end{pmatrix}.$$

Thus $f$ is real stable if and only if $bc-ad\ge0$. In particular the case $bc=ad$ is included for a nonzero $f$.

## Depends on

- [Real stable polynomials](../is-real-stable.md)
- [Rayleigh difference of a polynomial](rayleigh-difference.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Rayleigh differences after separating one variable](rayleigh-difference-in-the-remaining-variables.md)
- [The Rayleigh difference criterion for real stability](all-real-points.md)
- In Example 5.7, Brändén evaluates the mixed Rayleigh difference of the displayed bivariate polynomial as the negative determinant of its coefficient matrix.

## Expansion

Formalize the determinant form of the Rayleigh test in Brändén, Example 5.7 (v4, p. 10).

## Related results

- [Stable polynomials](../is-stable.md)

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* 216 (2007). Locators refer to [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4), the version read: §5, Theorem 5.6 and Example 5.7, pp. 9–10.
