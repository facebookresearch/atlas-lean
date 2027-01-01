# Integral second-kind cylinder mode and its singular end

For an integer $\ell\ge0$ and $x>0$, the real second-kind factor in the cylinder normalization satisfies

$$
K_\ell(x)=\frac12\int_0^\infty e^{-x(t+t^{-1})/2}t^{\ell-1}\,dt
=\int_0^\infty e^{-x\cosh u}\cosh(\ell u)\,du.
$$

It is $C^2$ on $(0,\infty)$ and solves

$$
x^2K_\ell''(x)+xK_\ell'(x)-(x^2+\ell^2)K_\ell(x)=0.
$$

For $0 < x\le1$ one has $K_\ell(x)\ge\log(1/x)/(2e)$. In particular $K_\ell(x)\to+\infty$ as $x\downarrow0$, including at order zero.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Asymptotics of the modified Bessel kernel](../../../operator-theory/integral-and-multiplication/free-laplacian/modified-bessel-k-asymptotics-and-continuation.md): the second integral uses that page's normalization on the positive real axis.

## Proof depends on

- [Integrability of the Bessel integrand](../../bessel-kernel/integrable-on-exp-neg-mul-add-inv-mul-cp.md): use real positive arguments and order $\ell$.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): substitute $t=e^u$ and pair the two half-lines.
- [Derivatives of the Bessel kernel](../../bessel-kernel/has-deriv-at-bessel-kernel-and-has-deriv.md): the kernel there equals $2K_\ell$ here. Its second derivative formula gives the differential equation.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): on $1\le t\le1/x$ the integrand before the factor $1/2$ is at least $1/(et)$.

## Sources

The normalization identity, differential equation in this normalization, and lower bound are derived here.
