# Oracle inequality for mirror averaging under a concave majorant

Let $Z_1,\ldots,Z_n$ be independent copies of $Z$ in a measurable space $\mathcal Z$, with $n\ge 1$. For an integer $M\ge 2$, let $\Delta_M$ be the probability simplex with vertices $e_1,\ldots,e_M$. Let $Q:\mathcal Z\times\Delta_M\to\mathbb R$ be measurable, with $A(u)=\mathbb E Q(Z,u)$ defined throughout the simplex and finite at its vertices.

Suppose $\beta>0$ and a Borel function $\Psi:\Delta_M\times\Delta_M\to[0,\infty)$ satisfy the following conditions. For each $v\in\Delta_M$, the function $u\mapsto\Psi(u,v)$ is concave, $\Psi(v,v)=1$, and for every $u\in\Delta_M$,

$$
\mathbb E\exp\left(\frac{Q(Z,v)-Q(Z,u)}{\beta}\right)\le\Psi(u,v).
$$

Then the mirror average $\widehat\theta_n$ with uniform initial weights, loss $Q$ and temperature $\beta$ satisfies

$$
\mathbb E A(\widehat\theta_n)\le\min_{1\le j\le M} A(e_j)+\frac{\beta\log M}{n}.
$$

The outer expectation is over the first $n-1$ observations. The logarithm is natural.

## Depends on

- [Mirror averaging with uniform initial weights](uniform-mirror-averaging.md)
- [Weight vectors of the standard simplex](../../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- The log-sum-exp increment identity and telescoping bound in (4.2)–(4.5).
- Jensen's inequality for integrals with the concave logarithm on the positive half-line, applied to the integral over the last observation in the first step of (4.6).

## Sources

- A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, Annals of Statistics 36 (2008), [electronic reprint, arXiv:math/0511468v4](https://arxiv.org/pdf/math/0511468v4), §1, pp. 1–2 (risk), §3, (3.2)–(3.4) (estimator), and §4, pp. 7–10, Theorem 4.2 (hypotheses and bound), Lemma 4.1, (4.2)–(4.6) (uniform start and proof).
