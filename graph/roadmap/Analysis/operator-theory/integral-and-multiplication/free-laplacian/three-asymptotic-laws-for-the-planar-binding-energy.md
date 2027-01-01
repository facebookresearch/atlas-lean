# Three asymptotic laws for the planar binding energy

Fix a nonzero $g\in C_c^\infty(\mathbb R^2;\mathbb C)$. In momentum coordinates for the unitary Fourier transform with phase $e^{-ix\cdot p}$, take the operator on $L^2(\mathbb R^2,dp)$ given by

$$
(H_\lambda u)(p)=|p|^2u(p)-\lambda g(p)\langle g,u\rangle,\qquad
D(H_\lambda)=\{u\in L^2:|p|^2u\in L^2\},\quad \lambda\ge 0.
$$

The inner product is linear in its second argument. With $d\omega$ denoting arclength on the unit circle, set

$$
f(s)=\frac12\int_{S^1}|g(\sqrt{s}\,\omega)|^2\,d\omega\quad(s\ge 0),\qquad
I(t)=\int_0^\infty\frac{f(s)}{s+t}\,ds\quad(t>0).
$$

Write $I(0+)=\lim_{t\downarrow 0} I(t)$ and $\lambda_c=1/I(0+)$, with $1/\infty=0$. For $\lambda>\lambda_c$ write $-E$ for the negative eigenvalue of $H_\lambda$, so $E=E(\lambda)>0$ satisfies $I(E)=1/\lambda$. The following laws hold as $\lambda\downarrow\lambda_c$ from above. All logarithms are natural. The bounds hold uniformly for sufficiently small positive $\lambda-\lambda_c$ at fixed $g$. No uniformity is asserted across changes in the order of vanishing.

If $g(0)\ne 0$, then $\lambda_c=0$. Define

$$
A=\pi|g(0)|^2,\qquad C=\int_0^\infty\frac{f(s)-A\mathbf 1_{(0,1)}(s)}{s}\,ds,\qquad
e_0=e^{C/A}\exp\!\left(-\frac{1}{A\lambda}\right).
$$

With this cutoff at $s=1$, the integral for $C$ converges absolutely and

$$
E=e_0\bigl[1+O_g\bigl(e_0(1+|\log e_0|)\bigr)\bigr].
$$

Suppose now that $g(0)=0$. Then $\lambda_c>0$. Set

$$
h=\frac{1}{\lambda_c}-\frac{1}{\lambda}>0,\qquad
B=\frac{\pi}{2}\bigl(|\partial_1g(0)|^2+|\partial_2g(0)|^2\bigr)
$$

using derivatives in the two real coordinates. For $B>0$ one has

$$
h=BE\log(1/E)+O_g(E),\qquad E\sim\frac{h}{B\log(1/h)}.
$$

For $B=0$, including when $g$ vanishes near zero, one has

$$
0 < D=\int_0^\infty\frac{f(s)}{s^2}\,ds < \infty,\qquad
E=\frac{h}{D}+O_g\bigl(h^2(1+|\log h|)\bigr).
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Eventual domination by one constant](../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md) and [Relative error of smaller order](../../../asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md) for $O_g$ and $\sim$.

## Proof depends on

- [Rank-one planar binding criterion including the threshold eigenspace](rank-one-planar-binding-criterion-including-the-threshold-eigenspace.md) for the positive root and the value of the threshold.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md) along the rays through the origin.
- [Integral affine reciprocal](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md) for the integral of $1/(s+E)$ on the unit interval.
- [Taylor remainder of the real exponential at zero](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/exponential-taylor-remainder-at-zero.md) and [The logarithm grows more slowly than every positive power](../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/logarithm-is-little-o-of-every-positive-power.md) for inversion.

## Expansion

Separate the angular Taylor estimate from the endpoint estimates for the Stieltjes integral. Keep the constant term for a nonzero value at the origin. For a vanishing value, distinguish the logarithmic contribution of a nonzero linear term from the finite second inverse moment. Invert each estimate on the positive branch.

## Sources

The three energy laws are derived here. For the conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), free operator, Fourier domain and spectral measure, §7.3, (7.31)–(7.34), p. 198 (not read; unverified), and rank-one perturbation, §6.1, Problem 6.4, p. 160 (not read; unverified).
