# Concentration of the uniform deviation

Let $z_1, \dots, z_n$, with $n \ge 1$, be independent and identically distributed examples with law $P$, a probability measure on a measurable space, and let $\mathcal{F}$ be a class of predictors, possibly empty, whose losses $z = (x, y) \mapsto \ell(y, f(x))$ are measurable with values in $[0, \ell_\infty]$ for some $\ell_\infty > 0$. With $R(f) = \mathbb{E}_P\, \ell(y, f(x))$ and $\hat R(f) = \frac1n \sum_{k=1}^n \ell(y_k, f(x_k))$ the expected and empirical risks, consider the uniform deviation

$$
H(z_1, \dots, z_n) = \sup_{f \in \mathcal{F}} \big(R(f) - \hat R(f)\big),
$$

read as $0$ when $\mathcal{F}$ is empty, and assume that $H$ is a measurable function of the sample. Then for every $\delta \in (0, 1]$, with probability at least $1 - \delta$,

$$
H \le \mathbb{E}[H] + \ell_\infty \sqrt{\frac{\log(1 / \delta)}{2n}}.
$$

## Related topics

- [The Rademacher risk bound](rademacher-complexity/risk-le-empirical-add-rademacher.md): for a finite class, a loss bounded by a dominating cost with values in $[0, 1]$, $n \ge 1$ and $0 < \delta < 1$, with probability at least $1 - \delta$ every predictor has expected loss at most its empirical cost plus twice the expected Rademacher complexity of the cost vectors plus $\sqrt{8 \log(2/\delta)/n}$.
- [Rademacher complexity](rademacher-complexity/README.md): the empirical Rademacher complexity of sets of value vectors and the bounds built on it.

## Sources

- F. Bach, *Learning Theory from First Principles*, MIT Press (2024); author PDF dated 26 May 2025 at <https://www.di.ens.fr/~fbach/ltfp_book.pdf> (page numbers are those printed in that PDF), Section 4.4.1, printed page 87 (McDiarmid's inequality applied to the uniform deviation), and Section 1.2.2, Proposition 1.3, printed page 13 (McDiarmid's inequality with a common constant). The source writes the bound with probability greater than $1 - \delta$ for $\delta \in (0, 1)$, with the loss bounded on the support of the data; the bound with probability at least $1 - \delta$, for every $\delta \in (0, 1]$, is derived here.
