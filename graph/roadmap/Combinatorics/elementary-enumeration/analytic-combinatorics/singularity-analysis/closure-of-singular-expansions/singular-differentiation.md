# Differentiation of a singular expansion

Let $R>1$ and $0<\theta<\pi/2$. Write $D_{R,\theta}$ for the part of $|z|<R$ with $z\ne1$ and $|\arg(z-1)|>\theta$, using principal argument. Suppose $f$ is holomorphic on $D=D_{R,\theta}$. For $\alpha\in\mathbb C$, use the power $(1-z)^{\alpha}=\exp(\alpha\operatorname{Log}(1-z))$ with the principal logarithm. Let $J$ be a nonnegative integer, $c_0,\ldots,c_J$ and $\alpha_0,\ldots,\alpha_J$ complex numbers, and $A$ real. Suppose that

$$
f(z)=\sum_{j=0}^{J}c_j(1-z)^{\alpha_j}+O\bigl(|1-z|^{A}\bigr)\qquad(z\longrightarrow1,\ z\in D).
$$

For every integer $r\ge1$, the derivative $f^{(r)}$ is holomorphic on $D$. For every $1<R'<R$ and $\theta<\theta'<\pi/2$, its expansion is

$$
f^{(r)}(z)=(-1)^r\sum_{j=0}^{J}c_j\,\alpha_j(\alpha_j-1)\cdots(\alpha_j-r+1)\,(1-z)^{\alpha_j-r}+O\bigl(|1-z|^{A-r}\bigr)\qquad(z\longrightarrow1,\ z\in D_{R',\theta'}).
$$

The product convention includes polynomial terms: the multiplier is zero for $\alpha_j\in\{0,\ldots,r-1\}$. Where both gamma values are finite the falling product is $\Gamma(\alpha_j+1)/\Gamma(\alpha_j+1-r)$. The estimate on the remainder is on the indicated smaller domain, not on the original one.

## Depends on

- [Delta domains](../transfer-theorems/delta-domain.md)
- [Algebraic and logarithmic model functions](../transfer-theorems/algebraic-logarithmic-models.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: Definition VI.1, p. 389; §VI.10.1, Theorem VI.8, Fig. VI.14 and (53), pp. 419–420. The theorem specifies termwise differentiation; its proof specifies the two strict domain inequalities and illustrates the contour rather than prescribing its radius multiplier.
- For the finite product and the range of the gamma quotient: same edition, §VI.2, the product before (11) and (11), p. 380; Appendix B.3, (11), p. 744, and (15), p. 746.
