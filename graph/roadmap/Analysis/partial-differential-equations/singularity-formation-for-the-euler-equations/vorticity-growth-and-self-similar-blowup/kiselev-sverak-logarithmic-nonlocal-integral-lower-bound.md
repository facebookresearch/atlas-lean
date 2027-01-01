# Logarithmic lower bound for the nonlocal vorticity integral

Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). Suppose that, for sufficiently small $\delta>0$, the smooth initial data satisfy

$$
0\le\omega_0(x)\le 1\quad(x\in D^+),\qquad
\omega_0(x)=1\quad(x\in D^+,\ x_1\ge\delta).
$$

Write

$$
Q(x_1,x_2)=D^+\cap\{y:y_1\ge x_1,\ y_2\ge x_2\},\qquad
\Omega(x_1,x_2,t)=\frac{4}{\pi}
\int_{Q(x_1,x_2)}\frac{y_1y_2}{|y|^4}\omega(y,t)\,dy.
$$

There are positive universal constants $c_1,c_2,C_1$ such that, for every $t\ge 0$ and $x\in D^+$ with $|x|<\delta$,

$$
\Omega(x_1,x_2,t)
\ge c_1\int_{c_2\sqrt{\delta}}^1
\int_{\pi/6}^{\pi/3}\frac{1}{r}\,d\phi\,dr
\ge C_1\log\delta^{-1}.
$$

Here $r$ and $\phi$ are polar coordinates about the origin.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Odd-symmetric half-disk Biot–Savart law](kiselev-sverak-half-disk-biot-savart-law.md)
- [Schauder estimates and classical Dirichlet solvability](../../elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/schauder-interior-and-boundary-estimates.md)
- [Recovery from Dirichlet data and the Laplacian](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-representation.md)
- [Divergence theorem for fields continuously differentiable up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/divergence-theorem-up-to-the-boundary.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [The radial factor in the plane integral](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Integral affine reciprocal](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md)

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, logarithmic lower estimate for the integral in the velocity representation; Section 4, opening initial-data choice, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
