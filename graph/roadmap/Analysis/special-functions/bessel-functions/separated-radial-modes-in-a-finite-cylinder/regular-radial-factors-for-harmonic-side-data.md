# Regular radial factors for harmonic side data

Let $a,\beta>0$ and let $\ell\ge0$ be an integer. Use the second-kind normalization

$$
K_\ell(x)=\frac12\int_0^\infty e^{-x(t+t^{-1})/2}t^{\ell-1}\,dt\qquad(x>0).
$$

Every real $C^2$ solution on $(0,a)$ of the modified Bessel equation

$$
r^2R''(r)+rR'(r)-(\beta r^2+\ell^2)R(r)=0
$$

has a unique representation

$$
R(r)=A I_\ell(\sqrt\beta\,r)+B K_\ell(\sqrt\beta\,r),\qquad A,B\in\mathbb R.
$$

The factor $R$ is bounded near zero if and only if $B=0$, including for $\ell=0$.

For a nonzero harmonic mode under the hypotheses of the [radial equation for a harmonic cylinder mode](radial-equation-for-a-harmonic-cylinder-mode.md), with height $b$ and axial index $m$, this selects

$$
R(r)=C I_\ell(m\pi r/b)\qquad(0\le r\le a)
$$

for a unique nonzero real $C$, using the continuous extension at both endpoints.

## Depends on

- [Radial equation for a harmonic cylinder mode](radial-equation-for-a-harmonic-cylinder-mode.md)
- [Modified Bessel function of the first kind](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i.md)
- [The scaled first-kind series at the axis](scaled-first-kind-series-at-the-axis.md): the normalization of the regular factor.
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Integrability of the Bessel integrand](../../bessel-kernel/integrable-on-exp-neg-mul-add-inv-mul-cp.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Radial equation for a harmonic cylinder mode](radial-equation-for-a-harmonic-cylinder-mode.md)
- [The scaled first-kind series at the axis](scaled-first-kind-series-at-the-axis.md)
- [Derivatives of the Bessel kernel](../../bessel-kernel/has-deriv-at-bessel-kernel-and-has-deriv.md): the kernel there is $2K_\ell$ in the normalization above.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Expansion

- Divergence of $K_\ell(x)$ as $x\downarrow0$, including for $\ell=0$.
- The basis $I_\ell(\sqrt\beta\,r), K_\ell(\sqrt\beta\,r)$ of the radial solution space on $(0,a)$.
- The criterion $B=0$ for boundedness near the axis.

## Sources

The two-solution classification and the boundedness criterion are derived here. For the cylinder equation and its regular radial factor $C I_\ell(m\pi r/b)$:

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation, (8.2.13), and its regular radial solution, p. 276; §4.1.2, Proposition 4.1.1, p. 129. See §6.3.1, (6.3.3), p. 219, for the polar Laplacian and Example 4.2.4, p. 133, for the periodic angular factor.
