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

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [The Gaussian conserves total mass](../../heat-equation/fick-diffusion/gauss-mass.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md)
- [Erfc le gauss](../../heat-equation/fick-diffusion/erfc-le-gauss.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.5), printed pp. 106–107, for the half-line heat equation with a zero-temperature or insulated endpoint and its two reflected Gaussian kernels. The main result is derived here.
