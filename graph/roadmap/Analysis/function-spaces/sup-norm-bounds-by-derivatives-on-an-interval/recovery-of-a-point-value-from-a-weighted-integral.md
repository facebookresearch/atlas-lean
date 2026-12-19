# Recovery of a point value from a weighted integral

Let $w:[0,1]\to\mathbb R$ be continuous, with $\int_0^1 w(s)\,ds=1$. For each $x\in[0,1]$, form the kernel

$$
K_x(t)=
\begin{cases}
\displaystyle\int_0^t w(s)\,ds, & 0\le t\le x,\\[4pt]
\displaystyle-\int_t^1 w(s)\,ds, & x<t\le 1.
\end{cases}
$$

For any $u\in C^1([0,1];\mathbb C)$ and every $x\in[0,1]$, the difference between $u(x)$ and its weighted integral is

$$
u(x)-\int_0^1 w(t)u(t)\,dt
=\int_0^1 K_x(t)u'(t)\,dt.
$$

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=22), World Scientific, 2001, §10.4, Lemma 10.24, printed pp. 265–266.

## Related topics

- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)
