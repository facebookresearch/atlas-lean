# Applying the Abel operator $\mathcal Ag(E)=\int_0^Eg(e)(E-e)^{-1/2}\,de$ twice gives $\pi\int_0^Eg$, so $\mathcal A$ is injective on continuous functions

Let $0<E_*\le\infty$ and let $g:[0,E_*)\to\mathbb R$ be Lebesgue measurable and integrable on $[0,E]$ for every $0<E<E_*$. For $0<E<E_*$ put

$$(\mathcal Ag)(E)=\int_0^E\frac{g(e)}{\sqrt{E-e}}\,de .$$

Here the integral is taken where $\int_0^E|g(e)|(E-e)^{-1/2}\,de<\infty$, and $(\mathcal Ag)(E)=0$ otherwise.

Then for every $0<E<E_*$ the integral $(\mathcal Ag)(e)$ converges absolutely for almost every $e\in(0,E)$, the function $e\mapsto(\mathcal Ag)(e)(E-e)^{-1/2}$ is integrable on $(0,E)$, and

$$\bigl(\mathcal A(\mathcal Ag)\bigr)(E)=\pi\int_0^Eg(e)\,de .$$

This is the classical Abel inversion formula. Consequently, if $g$ and $\widetilde g$ are continuous on $[0,E_*)$ and $\mathcal Ag=\mathcal A\widetilde g$ almost everywhere on $(0,E_*)$, then $g=\widetilde g$ on $[0,E_*)$.

## Depends on

- Lebesgue integrals on intervals (plain text).

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): with $|g|$, for integrability on the product space.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): to pass from the finite nonnegative integral to integrability.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): to exchange the order of integration over $0<s<e<E$.
- [Change of variables in the Lebesgue integral on the line](change-of-variables-on-an-interval.md): with $e=s+(E-s)\tau$, for the nonnegative kernel.
- [The standard arcsine density](../../../Probability/random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/arcsine-pdfreal.md) and [Normalisation of the arcsine density](../../../Probability/random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/integral-arcsine-pdfreal.md): $\int_0^1\tau^{-1/2}(1-\tau)^{-1/2}\,d\tau=\pi$.
- [Derivative of an interval integral at the upper endpoint](derivative-of-an-interval-integral-at-the-upper-endpoint.md): differentiating $E\mapsto\int_0^Eg$, for the injectivity.

## Related topics

- [Herglotz–Wiechert seismic velocity Abel inversion](../../../EarthScience/geophysical-data-and-inversion/seismic-and-electromagnetic-inverse-theory/herglotz-wiechert-seismic-abel-inversion.md)

## Expansion

- Formalize the composition of the Abel operator with itself and its injectivity on continuous functions.

## Sources

- The result is derived here.
