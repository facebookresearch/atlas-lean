# The bounded radial branch in a harmonic cylinder mode

Let $a,\beta>0$ and let $\ell\ge0$ be an integer. Write $I_\ell$ and $K_\ell$ for the modified Bessel functions of the first and second kinds, with $K_\ell$ equal to half the archimedean Bessel kernel on the positive real axis. The real $C^2$ solutions on $(0,a)$ of

$$
r^2R''(r)+rR'(r)-(\beta r^2+\ell^2)R(r)=0
$$

are exactly the functions

$$
R(r)=A I_\ell(\sqrt\beta\,r)+B K_\ell(\sqrt\beta\,r),\qquad A,B\in\mathbb R,
$$

with unique coefficients. Such a solution is bounded near zero if and only if $B=0$. In that case its limit is $A$ for $\ell=0$ and zero for $\ell>0$.

For a nonzero mode under the hypotheses of the [radial equation for a harmonic cylinder mode](radial-equation-for-a-harmonic-cylinder-mode.md), the cylinder height is $b>0$, the axial index is an integer $m\ge1$, and $\beta=(m\pi/b)^2$. The continuous extension of its radial factor satisfies

$$
R(r)=C I_\ell(m\pi r/b)\qquad(0\le r\le a)
$$

for a unique nonzero real constant $C$.

## Depends on

- [Radial equation for a harmonic cylinder mode](radial-equation-for-a-harmonic-cylinder-mode.md): the separated mode and its endpoint conditions.
- [Modified Bessel function of the first kind](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i.md)
- [Integral second-kind cylinder mode and its singular end](integral-second-kind-cylinder-mode-and-its-singular-end.md): the normalization of $K_\ell$ and its divergence at zero, even for $\ell=0$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [The scaled first-kind series at the axis](scaled-first-kind-series-at-the-axis.md): $F(r)=I_\ell(\sqrt\beta\,r)$ is a positive solution on $(0,a)$ with a finite limit at the axis.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): rescale the second-kind equation by $x=\sqrt\beta\,r$.
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for a second solution $H$ use $W(F,H)=FH'-F'H$.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the radial equation gives $(rW(F,H))'=0$.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): use compact subintervals of $(0,a)$ for the weighted Wronskian and, when it vanishes, the ratio $H/F$.

## Sources

The two-solution classification and boundedness criterion are derived here. For the cylinder equation and its regular radial factor only:

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation (8.2.13) and its regular radial solution, p. 276 (not read; unverified); §4.1.2, Proposition 4.1.1, p. 129 (not read; unverified). See §6.3.1, (6.3.3), p. 219 (not read; unverified) for the polar Laplacian and Example 4.2.4, p. 133 (not read; unverified) for the periodic angular factor.
