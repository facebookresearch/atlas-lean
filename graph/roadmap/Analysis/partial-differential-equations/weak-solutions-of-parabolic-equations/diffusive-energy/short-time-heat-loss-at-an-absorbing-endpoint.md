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

- [Gaussian solution of the diffusion equation on the line](../../heat-equation/fick-diffusion/gauss.md): use the unit-mass one-dimensional Gaussian with diffusivity $k$. The heat content here is the integral of temperature, not its squared $L^2$ norm.
- [Complementary error function](../../heat-equation/fick-diffusion/erfc.md): $\operatorname{erfc}(s)=1-(2/\sqrt\pi)\int_0^s e^{-v^2}\,dv$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): the absolute double integrals are bounded by $2\|g\|_1$ since each translated Gaussian has integral at most one on the positive half-line. We may integrate first in $x$.
- [The Gaussian conserves total mass](../../heat-equation/fick-diffusion/gauss-mass.md): evenness and unit mass give $\int_0^\infty[G_t(x-y)+G_t(x+y)]\,dx=1$. To obtain the Dirichlet integral subtract twice $\int_y^\infty G_t(z)\,dz$, which is one half of $\operatorname{erfc}(y/(2\sqrt{kt}))$ before doubling. These are precisely the two mass formulas.
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md): let $h=2\sqrt{kt}$. For $j=0,1,2$, interchanging the nonnegative integrals gives $\int_0^\infty s^j\operatorname{erfc}(s)\,ds=2[(j+1)\sqrt\pi]^{-1}\int_0^\infty v^{j+1}e^{-v^2}\,dv$. Substitution or one integration by parts yields $1/\sqrt\pi$, $1/4$, and $1/(3\sqrt\pi)$, respectively. After $y=hs$, the constant and linear terms therefore contribute $Ah/\sqrt\pi+Bh^2/4$.
- [Erfc le gauss](../../heat-equation/fick-diffusion/erfc-le-gauss.md): choose $\eta>0$ so $|g(y)-A-By|\le Cy^2$ on $(0,\eta)$. Its contribution there is bounded by $Ch^3\int_0^\infty s^2\operatorname{erfc}(s)\,ds$. On $y\ge\eta$ the contribution of $g$ is at most $2\sqrt2\|g\|_1 e^{-\eta^2/(2h^2)}$. The same tail for $A+By$ is exponentially small: factor $e^{-\eta^2/(4h^2)}$ out of $e^{-y^2/(2h^2)}$ and integrate $(|A|+|B|y)e^{-y^2/(4h^2)}$. Hence all omitted terms are $O(h^3)$, as claimed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.5), printed pp. 106–107, for the half-line equation and reflected kernels; (3.2.9), printed p. 107, states the unit spatial integral of the Neumann kernel; proving it, which gives conservation of total heat for the insulated endpoint, is posed as an exercise in Exercise 3.2.1(a), printed p. 107. Deriving the two half-line solution formulas by continuation is posed as an exercise in Problem 2(a)–(b), printed p. 121. The integrated Dirichlet deficit and its two initial-trace coefficients are deductions here from the reflected kernels.
