# Exact excess and excursion cost of a quartic transition

Let $v\colon\mathbb R\to\mathbb R$ be absolutely continuous on each compact interval, with $v(z)\to-1$ as $z\to-\infty$ and $v(z)\to1$ as $z\to+\infty$. No monotonicity or bound by the two wells is assumed. Put

$$
F(s)=\tfrac14(s^2-1)^2,\qquad c_0=\int_{-1}^1\sqrt{2F(s)}\,ds=\frac{2\sqrt2}{3}.
$$

With $v'$ the almost everywhere derivative, the transition energy satisfies the exact identity

$$
E(v):=\int_{\mathbb R}\left(\tfrac12(v')^2+F(v)\right)dz
=c_0+\frac12\int_{\mathbb R}\left(v'-\frac{1-v^2}{\sqrt2}\right)^2 dz.
$$

Both integrals over the line are nonnegative Lebesgue integrals in $[0,\infty]$. In particular $E(v)\ge c_0$ even when the derivative is not locally square integrable.

For $\delta>0$, if $|v(z_0)|\ge1+\delta$ at some $z_0\in\mathbb R$, then

$$
E(v)\ge c_0+\sqrt2\left(\delta^2+\frac{\delta^3}{3}\right).
$$

## Depends on

- [Absolutely continuous function on an interval](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the quartic potential.
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md), for the normalization of $c_0$.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Mean value theorem for real functions](../../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Fréchet derivative of a composition](../../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Monotone convergence theorem](../../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Value of the surface tension](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-tension-eq.md)

## Expansion

- Separate the integrable boundary term on compact intervals from the two nonnegative integrals when completing the square.
- Estimate the costs on the two sides of an excursion point without imposing an order on the intermediate values.

## Sources

The energy identity and excursion bound are derived here.
