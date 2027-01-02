# The product of the circle arcs cut out by $k\ge2$ points is at most $L^{k-2}$ times the two-point arc product of any pair of them

Let $L>0$. For $k\ge1$ and points $x_1,\dots,x_k$ of the circle $\mathbb R/L\mathbb Z$, let $P_k(x_1,\dots,x_k)$ be the product of the lengths of the $k$ arcs into which the points cut the circle, with $P_k=0$ when two points coincide; thus $P_1=L$ and $P_2(x,y)=d(x,y)(L-d(x,y))$, where $d(x,y)=\min_{j\in\mathbb Z}|x-y+jL|$.

**Lemma.** For $k\ge2$, points $x_1,\dots,x_k$ of the circle and indices $i\ne j$,

$$
P_k(x_1,\dots,x_k)\le L^{k-2}\,P_2(x_i,x_j).
$$

Consequently, for every finite positive measure $\nu$ of mass $m$ on the circle,

$$
\int P_k\,d\nu^{\otimes k}\le(Lm)^{k-2}\int P_2\,d\nu^{\otimes2}.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md), rescaled to length $L$.
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for integrating out the $k-2$ remaining points.
- Each arc has length at most $L$, and the arcs lying in either of the two segments between two given points have total length equal to that segment's length (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
