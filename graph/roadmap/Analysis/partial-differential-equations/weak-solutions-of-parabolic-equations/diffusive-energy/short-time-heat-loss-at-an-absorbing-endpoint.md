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

- [Gaussian solution of the diffusion equation on the line](../../parabolic-equations/heat-equation/fick-diffusion/gauss.md)
- [Complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md)
- [Reflected heat kernels on the positive half-line](../../parabolic-equations/heat-equation/heat-kernel-initial-value-construction-in-one-di/boundary-forcing-for-half-line-heat-flow/reflected-heat-kernels-on-the-positive-half-line.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The Gaussian conserves total mass](../../parabolic-equations/heat-equation/fick-diffusion/gauss-mass.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Tail integral form of the complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc-tail.md)
- [Erfc le gauss](../../parabolic-equations/heat-equation/fick-diffusion/erfc-le-gauss.md)

## Expansion

A good expansion links:

- a page stating that for $y>0$ the half-line integrals of the two reflected kernels are $\int_0^\infty[G_t(x-y)+G_t(x+y)]\,dx=1$ and $\int_0^\infty[G_t(x-y)-G_t(x+y)]\,dx=1-\operatorname{erfc}(y/(2\sqrt{kt}))$;
- a page stating the moments $\int_0^\infty s^j\operatorname{erfc}(s)\,ds$ for $j=0,1,2$, namely $1/\sqrt\pi$, $1/4$ and $1/(3\sqrt\pi)$;
- [Gaussian solution of the diffusion equation on the line](../../parabolic-equations/heat-equation/fick-diffusion/gauss.md);
- [Complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md);
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md);
- [The Gaussian conserves total mass](../../parabolic-equations/heat-equation/fick-diffusion/gauss-mass.md);
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md);
- [Tail integral form of the complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc-tail.md);
- [Erfc le gauss](../../parabolic-equations/heat-equation/fick-diffusion/erfc-le-gauss.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.5), printed pp. 106–107, for the half-line heat equation with a zero-temperature or insulated endpoint and its two reflected Gaussian kernels.

- M. van den Berg and P. B. Gilkey, *Heat content asymptotics of a Riemannian manifold with boundary*, J. Funct. Anal. 120 (1994), 48–71, Theorem 1.1(b)–(c), p. 49, gives the first two boundary coefficients for smooth data in the compact Dirichlet setting. The exact complementary-error-function deficit and the half-line conclusion for integrable data with only a two-term expansion at zero are derived here.
