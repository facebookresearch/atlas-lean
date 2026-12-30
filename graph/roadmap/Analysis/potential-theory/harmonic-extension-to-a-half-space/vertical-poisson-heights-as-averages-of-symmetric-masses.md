# The imaginary part of the Borel transform of a finite measure on a vertical line is an average of its symmetric interval masses

Let $\mu$ be a finite positive Borel measure on $\mathbb R$, $x\in\mathbb R$, $F(z)=\int(t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$, and $m(r)=\mu([x-r,x+r])$ for $r\ge0$.

**Lemma.** For every $y>0$,

$$
\operatorname{Im}F(x+iy)=\int\frac{y}{(t-x)^2+y^2}\,d\mu(t)=\frac1y\int_0^\infty m(ys)\,\frac{2s}{(1+s^2)^2}\,ds .
$$

Consequently, for every real $\alpha$,

$$
y^{1-\alpha}\operatorname{Im}F(x+iy)=\int_0^\infty\frac{m(ys)}{(ys)^\alpha}\,\frac{2s^{1+\alpha}}{(1+s^2)^2}\,ds .
$$

If $\mu=0$ both sides vanish.

## Depends on

- [Stieltjes inversion formula](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md), for the transform of a finite positive measure.
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md), for taking imaginary parts under the integral.
- [The integral from upper level sets](../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md), for writing the integral of the nonnegative kernel through its upper level sets.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md), for passing between the nonnegative and the real integral, both finite.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md), for the change of variables from the level to the half-length.
- The upper level sets of $t\mapsto y/((t-x)^2+y^2)$ are closed intervals centred at $x$ (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
