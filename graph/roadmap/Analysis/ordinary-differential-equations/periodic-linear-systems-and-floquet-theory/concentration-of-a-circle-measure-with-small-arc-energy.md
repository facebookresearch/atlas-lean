# A finite measure on a circle with small two-point arc energy puts almost all of its mass near one point

Let $L>0$, $d(x,y)=\min_{j\in\mathbb Z}|x-y+jL|$ on the circle $\mathbb R/L\mathbb Z$, and let $\nu$ be a finite positive measure on the circle with mass $M>0$. Put

$$
I(\nu)=\int\!\int d(x,y)\bigl(L-d(x,y)\bigr)\,d\nu(x)\,d\nu(y).
$$

**Lemma.** For every $\varepsilon$ with $0<\varepsilon\le L/4$ there is a point $a$ of the circle with

$$
\nu\bigl(\{x:d(a,x)\ge\varepsilon\}\bigr)\le\frac{2\,I(\nu)}{M\varepsilon L}.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md), rescaled to length $L$.
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for writing the double integral as an iterated integral.
- On $[\varepsilon,L/2]$ the function $d\mapsto d(L-d)$ is at least $\varepsilon L/2$, and a nonnegative function with integral at most $c$ against a measure of mass $M$ is at most $c/M$ at some point (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
