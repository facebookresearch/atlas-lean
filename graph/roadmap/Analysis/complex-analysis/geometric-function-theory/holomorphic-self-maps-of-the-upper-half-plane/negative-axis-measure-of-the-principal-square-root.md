# Negative-axis measure of the principal square root

For $z\in\mathbb C\setminus(-\infty,0]$, choose the square root that is positive on the positive real axis. In the Herglotz representation with kernel $(\lambda-z)^{-1}-\lambda/(1+\lambda^2)$, its real constant is $1/\sqrt2$, its linear coefficient is zero, and its measure is supported on $(-\infty,0]$ with density $\sqrt{-\lambda}/\pi$ on the negative axis. Thus

$$\sqrt z=\frac{1}{\sqrt2}+\frac{1}{\pi}\int_{-\infty}^0\left(\frac{1}{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)\sqrt{-\lambda}\,d\lambda.$$

The subtraction takes place before integration, and the measure has no point mass at zero.

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the density multiplies ordinary Lebesgue measure on the real line.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the compensated kernel, including its weight, is a single complex-valued integrand.

## Proof depends on

- [Comparison test for improper integrals](../../../real-functions/integration/improper-integrals/improper-integral-comparison-test.md): after $t=-\lambda$, the combined integrand is $\sqrt t(zt-1)/[(t+z)(1+t^2)]$. Its tail is $O(t^{-3/2})$ uniformly on compact subsets of the slit plane. Near zero it is $O(\sqrt t)$ there. The $z$-derivative has the same integrable bounds, so the integral is holomorphic.
- [Arctangent integral](../../cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): on the positive real axis, differentiate with respect to $z=x>0$. The substitution $t=xs^2$ reduces the integral derivative before division by $\pi$ to $2x^{-1/2}\int_0^\infty s^2/(1+s^2)^2\,ds=\pi/(2\sqrt x)$, using the arctangent integral.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): the analytic derivatives agree on the positive real axis and hence on the connected slit plane. The two functions differ by a real constant since both are real for $x>0$. At $z=i$ the compensated integral is purely imaginary, while $\operatorname{Re}\sqrt i=1/\sqrt2$; thus the constant in the displayed equality is fixed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), AMS Graduate Studies in Mathematics 157 (2014), §3.4, the principal branch example on p. 120, the representation convention (3.94)–(3.96) on p. 121, and the square-root example after the proof of Theorem 3.20 on p. 122. The measure normalization in the displayed identity above is independently checked in this convention.
