# Klein-Rio concentration around the mean for suprema of empirical processes

The supremum of a centered empirical process over a nonempty countable class of functions bounded by one satisfies a Bernstein-type lower-tail inequality around its mean with variance factor equal to the maximal variance plus twice the mean.

Let $Z_1, \dots, Z_n$ be independent random variables in a measurable space and $F$ a nonempty countable class of measurable functions with $\sup_f\|f\|_\infty \le 1$ and $\mathbb{E}f(Z_i) = 0$ for all $f \in F$ and $i$. Let

$$
S = \sup_{f \in F}\sum_{i=1}^{n}f(Z_i), \qquad v = \sup_{f \in F}\sum_{i=1}^{n}\mathbb{E}f(Z_i)^{2} .
$$

**Theorem (Klein-Rio).** For every $t > 0$,

$$
\Pr\big( S \le \mathbb{E}S - t \big) \le \exp\Big( -\frac{t^{2}}{2(v + 2\mathbb{E}S) + 3t} \Big).
$$

Here $\mathbb{E}S \ge 0$ because $F$ is nonempty and $S \ge \sum_i f(Z_i)$ for any fixed $f \in F$. The display is the Bernstein-type consequence of a sharper Bennett-form lower-tail inequality in the source (with the function $h(x) = (1+x)\log(1+x) - x$); the source also states a companion upper-tail inequality, from which it does not follow.

## Expansion

The proof uses the entropy method: a modified logarithmic Sobolev inequality for functions of independent variables, a tensorization argument that bounds the entropy of $e^{-\lambda S}$ by the expected sum of squared one-coordinate influences, and a careful differential inequality in $\lambda$ for the log-moment generating function whose solution yields the Bennett form with constants $2$ and $3$. Countability ensures measurability of the supremum. A good expansion adds pages for the entropy method and the differential inequality for the moment generating function.

## Depends on

- [Bousquet's concentration inequality for suprema of empirical processes](../localized-rademacher-and-fast-rates/bousquet-talagrand-empirical-process-inequality.md)

## Proof depends on

- [Bousquet's concentration inequality for suprema of empirical processes](../localized-rademacher-and-fast-rates/bousquet-talagrand-empirical-process-inequality.md)
- [Concentration of the uniform deviation](../../bounded-differences-uniform-deviation.md)

## Sources

- Thierry Klein, Emmanuel Rio, *Concentration around the mean for maxima of empirical processes*, Annals of Probability 33(3) (2005), Theorems 1.1 and 1.2 (upper and lower tails around the mean). <https://doi.org/10.1214/009117905000000044>
