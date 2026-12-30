# For $h$ integrable on every window $[-\sqrt E,\sqrt E]$, the Abel operator sends $G(e)=\int_{-\sqrt e}^{\sqrt e}h(u)(e-u^2)^{-1/2}\,du$ to $\pi\int_{-\sqrt E}^{\sqrt E}h$

Let $0<E_*\le\infty$ and let $h:(-\sqrt{E_*},\sqrt{E_*})\to\mathbb R$ be Lebesgue measurable and integrable on $[-\sqrt E,\sqrt E]$ for every $0<E<E_*$. For $0<e<E_*$ put

$$G(e)=\int_{-\sqrt e}^{\sqrt e}\frac{h(u)}{\sqrt{e-u^2}}\,du .$$

Here the integral is taken where $\int_{-\sqrt e}^{\sqrt e}|h(u)|(e-u^2)^{-1/2}\,du<\infty$, and $G(e)=0$ otherwise.

Then for every $0<E<E_*$ the integral $G(e)$ converges absolutely for almost every $e\in(0,E)$, the function $e\mapsto G(e)(E-e)^{-1/2}$ is integrable on $(0,E)$, and

$$\int_0^E\frac{G(e)}{\sqrt{E-e}}\,de=\pi\int_{-\sqrt E}^{\sqrt E}h(u)\,du .$$

If moreover $h$ is continuous, then $G(e)$ converges absolutely for every $0<e<E_*$, $G$ is continuous on $(0,E_*)$, and $G(e)\to\pi h(0)$ as $e\to0^+$; so $G$ extends to a continuous function on $[0,E_*)$.

## Depends on

- Lebesgue integrals on intervals (plain text).

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): with $|h|$, for integrability on the product space.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): to pass from the finite nonnegative integral to integrability.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): to exchange the order of integration over $u^2<e<E$.
- [Change of variables in the Lebesgue integral on the line](change-of-variables-on-an-interval.md): with $e=u^2+(E-u^2)\tau$ and $s=2\tau-1$, for the nonnegative kernels.
- [Change of variables on an injective differentiable image](../multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $u=\sqrt e\,s$ for the signed integrand $h$.
- [The standard arcsine density](../../../Probability/random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/arcsine-pdfreal.md) and [Normalisation of the arcsine density](../../../Probability/random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/integral-arcsine-pdfreal.md): $\int_0^1\tau^{-1/2}(1-\tau)^{-1/2}\,d\tau=\pi$.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the bound $\max|h|$ on a compact window.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the continuity of $G$ when $h$ is continuous.

## Related topics

- [Applying the Abel operator $\mathcal Ag(E)=\int_0^Eg(e)(E-e)^{-1/2}\,de$ twice gives $\pi\int_0^Eg$, so $\mathcal A$ is injective on continuous functions](abel-operator-applied-twice-integrates.md)

## Expansion

- Formalize the Abel transform of a symmetric-window integral.

## Sources

- The result is derived here.
