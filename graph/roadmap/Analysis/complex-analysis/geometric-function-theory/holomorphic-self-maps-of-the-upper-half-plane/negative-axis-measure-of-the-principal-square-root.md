# Negative-axis measure of the principal square root

Let $\sqrt z$ denote the holomorphic square root on $\mathbb C\setminus(-\infty,0]$ that is positive on the positive real axis. The function $\lambda\mapsto\sqrt{-\lambda}/(1+\lambda^2)$ is integrable on $(-\infty,0)$, and for every $z\in\mathbb C\setminus(-\infty,0]$

$$
\sqrt z=\frac1{\sqrt2}+\frac1\pi\int_{-\infty}^0\Bigl(\frac1{\lambda-z}-\frac{\lambda}{1+\lambda^2}\Bigr)\sqrt{-\lambda}\,d\lambda .
$$

So in the Herglotz form with compensated kernel $(\lambda-z)^{-1}-\lambda/(1+\lambda^2)$, this identity has real constant $1/\sqrt2$, linear coefficient zero and measure $d\mu(\lambda)=\pi^{-1}\sqrt{-\lambda}\,\mathbf 1_{\lambda<0}\,d\lambda$.

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the density multiplies ordinary Lebesgue measure on the real line.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the compensated kernel, including its weight, is a single complex-valued integrand.
- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): on the slit plane the chosen square root is $\exp(\operatorname{Log}(z)/2)$.

## Proof depends on

- [Comparison test for improper integrals](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-comparison-test.md): the endpoint bounds give absolute integrability of the compensated kernel.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on a small closed disk in the slit plane the derivative of the integrand has an integrable bound independent of the parameter, so differentiation may pass through the integral.
- [Arctangent integral](../../cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): evaluates $\int_0^\infty \sqrt t\,(t+x)^{-2}\,dt$ for $x>0$ after the substitution $t=xs^2$.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): agreement of holomorphic derivatives on the positive real axis determines their agreement throughout the slit plane.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), AMS Graduate Studies in Mathematics 157 (2014), §3.4, the principal branch example on p. 120, the representation convention (3.94)–(3.96) on p. 121, and the square-root example after the proof of Theorem 3.20 on p. 122. The example gives the constant $1/\sqrt2$, the absence of a linear term, the negative-axis support and the weight $\sqrt{-\lambda}$, printed without the factor $1/\pi$. Theorem 3.23, (3.104)–(3.105), p. 123, settles the normalization $1/\pi$ (not read; unverified).
