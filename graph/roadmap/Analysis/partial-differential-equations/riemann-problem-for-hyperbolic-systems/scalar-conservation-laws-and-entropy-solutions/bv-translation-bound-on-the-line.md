# An $L^1$ translation bound for functions of bounded variation on the line

Let $f:\mathbb R\to\mathbb R$ be Lebesgue integrable. Let $A$ consist of the points $x$ of approximate continuity of $f$: for each $a>0$,

$$
\lim_{r\downarrow 0}\frac{\big|\{z\in(x-r,x+r):|f(z)-f(x)|\ge a\}\big|}{2r}=0,
$$

where the outer bars in the numerator denote Lebesgue measure. Suppose the variation of $f$ on $A$ is finite, that is,

$$
V=\sup_{m\ge 1,\ x_0<\cdots<x_m,\ x_i\in A}
\sum_{i=1}^m |f(x_i)-f(x_{i-1})|<\infty.
$$

Then every $h\in\mathbb R$ satisfies

$$
\int_{\mathbb R}|f(x+h)-f(x)|\,dx\le |h|V.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $p=1$.
- [Approximate continuity](../../../real-functions/continuity-and-functional-equations/approximate-derivatives-and-monotonicity/approx-continuous-at.md)
- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): the set of allowed partition points is $A$.

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): translation invariance of Lebesgue measure.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): counting measure on the integer translates.

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2#page=8), *Expositiones Mathematicae* 28 (2010), 385–394. Version read: arXiv:0906.4883v2, §6, definition of variation preceding Lemma 11, p. 8, and Lemma 11 and proof, pp. 8–9.
