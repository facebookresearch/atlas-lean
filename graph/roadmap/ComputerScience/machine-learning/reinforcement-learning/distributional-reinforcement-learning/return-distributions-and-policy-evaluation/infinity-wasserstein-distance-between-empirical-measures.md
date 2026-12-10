# The ∞-Wasserstein distance between two empirical measures on the line

Let $n \ge 1$ be an integer, let $x_1, \dots, x_n$ and $y_1, \dots, y_n$ be real numbers, let $x^*_1 \le \dots \le x^*_n$ and $y^*_1 \le \dots \le y^*_n$ be the same numbers arranged in increasing order, and let

$$\mu = \frac1n \sum_{k=1}^n \delta_{x_k}, \qquad \nu = \frac1n \sum_{k=1}^n \delta_{y_k}$$

be the corresponding [empirical measures](../../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md), which are [probability distributions](../../../../../Probability/foundations/probability-measures/is-probability-measure.md). Then, with $d_\infty$ the $\infty$-Wasserstein distance of the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md) page,

$$d_\infty(\mu, \nu) = \max_{1 \le k \le n} \lvert x^*_k - y^*_k \rvert.$$

## Remarks

*The source.* Bobkov and Ledoux write: "Any collection of real numbers $x_1, \dots, x_n$ may be arranged in increasing order $x^*_1 \le \dots \le x^*_n$." (Section 4.1, p. 29) and "With every collection of real numbers $x_1, \dots, x_n$, we associate an “empirical” measure $\mu = \frac1n \sum_{k=1}^n \delta_{x_k}$." (p. 30), and state: "Lemma 4.2. Given two collections of real numbers $x_1, \dots, x_n$ and $y_1, \dots, y_n$, let $\mu$ and $\nu$ be the corresponding empirical measures. Then, for any $p \ge 1$, $W_p^p(\mu, \nu) = \frac1n \sum_{k=1}^n |x^*_k - y^*_k|^p$. In particular, $W_\infty(\mu, \nu) = \max_{1 \le k \le n} |x^*_k - y^*_k|$." (p. 30). Their $W_\infty$ is "$W_\infty(\mu, \nu) = \lim_{p \to \infty} W_p(\mu, \nu) = \sup_{p \ge 1} W_p(\mu, \nu)$" (Section 2.1, p. 7), and the proof of their Theorem 2.8 "shows that $W_\infty(\mu, \nu) = \inf_\pi \|d\|_{L^\infty(\pi)}$" (p. 11), the infimum over couplings $\pi$ of $\mu$ and $\nu$, with "$\|d\|_{L^\infty(\pi)} = \operatorname{ess\,sup} d(x, y)$" (p. 11).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Empirical measure of a sample](../../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Proof depends on

- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Sources

- S. Bobkov and M. Ledoux, *One-Dimensional Empirical Measures, Order Statistics, and Kantorovich Transport Distances*, Memoirs of the American Mathematical Society 261 (2019), no. 1259: Section 2.1 (p. 7) and the proof of Theorem 2.8 (p. 11), Section 4.1 and Lemma 4.2 with its proof (pp. 29–30).
