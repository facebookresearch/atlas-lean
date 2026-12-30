# Short-time heat loss at an absorbing endpoint

Fix $k>0$ and real initial temperature $g\in L^1(0,\infty)$. For the half-line heat equation $u_t=ku_{xx}$, take the reflected Gaussian solutions $u_D$ and $u_N$ with a zero-temperature or insulated endpoint, respectively. Thus at positive times the kernels are $G_t(x-y)-G_t(x+y)$ and $G_t(x-y)+G_t(x+y)$, where $G_t(z)=(4\pi kt)^{-1/2}\exp[-z^2/(4kt)]$. Write $M_0=\int_0^\infty g(y)\,dy$ and $M_D(t),M_N(t)$ for the corresponding integrals of temperature over the half-line.

The insulated endpoint preserves total heat: $M_N(t)=M_0$. For the absorbing endpoint the exact heat deficit is

$$
 M_0-M_D(t)=\int_0^\infty g(y)\,\operatorname{erfc}\!\left(\frac{y}{2\sqrt{kt}}\right)dy.
$$

Suppose a representative of $g$ has the expansion $g(y)=A+By+O(y^2)$ as $y\downarrow0$. Then

$$
 M_0-M_D(t)=\frac{2A}{\sqrt\pi}\sqrt{kt}+Bk t+O(t^{3/2})\qquad(t\downarrow0).
$$

The leading term can be present even though $u_D(0,t)=0$ for every positive time: no compatibility between $A$ and the prescribed endpoint temperature at the initial corner is assumed. For signed data the deficit is a signed difference of integrals, not necessarily a positive loss.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../../heat-equation/fick-diffusion/gauss.md)
- [Complementary error function](../../heat-equation/fick-diffusion/erfc.md)
- [Reflected heat kernels on the positive half-line](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/boundary-forcing-for-half-line-heat-flow/reflected-heat-kernels-on-the-positive-half-line.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/boundary-forcing-for-half-line-heat-flow/boundary-values-and-masses-of-the-reflected-kernels.md): unit Neumann mass in $x$ at every positive time, and zero Dirichlet boundary value.
- [Finite-time mass of the Dirichlet reflected kernel](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/boundary-forcing-for-half-line-heat-flow/finite-time-mass-of-the-dirichlet-reflected-kernel.md): the Dirichlet kernel has mass $1-\operatorname{erfc}(y/(2\sqrt{kt}))$ in $x$.
- Tonelli's theorem for the product of Lebesgue measures (Mathlib, `MeasureTheory.lintegral_prod`).
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrability as a finite integral of the absolute value.
- [Integral of a nonnegative integrable function](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): real integrals of nonnegative integrable functions as extended integrals.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanging the $x$ and $y$ integrals.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the substitution $y=2\sqrt{kt}\,s$.
- [The complementary error function is nonnegative on [0, ∞)](../../heat-equation/fick-diffusion/erfc-nonneg.md): $\operatorname{erfc}\ge0$ on $[0,\infty)$.
- [The complementary error function at zero](../../heat-equation/fick-diffusion/erfc-zero.md): $\operatorname{erfc}(0)=1$.
- [The complementary error function is strictly decreasing](../../heat-equation/fick-diffusion/erfc-strict-anti.md): monotonicity of $\operatorname{erfc}$.
- [First three moments of the complementary error function](../../heat-equation/fick-diffusion/first-three-moments-of-the-complementary-error-function.md): the moments of $\operatorname{erfc}$ of orders $0$, $1$ and $2$.
- [Erfc le gauss](../../heat-equation/fick-diffusion/erfc-le-gauss.md): the Gaussian bound on $\operatorname{erfc}$, for the part beyond a fixed $\delta$.
- [Gaussian integral](../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrability of the Gaussian (order zero).
- [Integrability of Gaussian moments of bounded data](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): integrability of the order-one Gaussian moment.
- [A polynomial divided by the exponential tends to zero](../../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/polynomial-growth-is-slower-than-exponential-gro/a-polynomial-divided-by-the-exponential-tends-to.md): exponential decay against powers.

## Expansion

- Check the half-line heat equation with the two endpoint conditions and its reflected kernels against Victor Ivrii, *Partial Differential Equations*, §3.2.1, (3.2.1)–(3.2.5), pp. 106–107.
- Check the first two boundary coefficients against M. van den Berg and P. B. Gilkey, *Heat content asymptotics of a Riemannian manifold with boundary*, J. Funct. Anal. 120 (1994), Theorem 1.1(b)–(c), p. 49.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.5), printed pp. 106–107, for the half-line heat equation with a zero-temperature or insulated endpoint and its two reflected Gaussian kernels.

- M. van den Berg and P. B. Gilkey, *Heat content asymptotics of a Riemannian manifold with boundary*, J. Funct. Anal. 120 (1994), 48–71, Theorem 1.1(b)–(c), p. 49, gives the first two boundary coefficients for smooth data in the compact Dirichlet setting. The exact complementary-error-function deficit and the half-line conclusion for integrable data with only a two-term expansion at zero are derived here.
