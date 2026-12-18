# Stone universal consistency of local averaging rules

Stone's theorem gives conditions on probability weights under which local averaging regression estimates are universally consistent in mean square, and shows that k-nearest-neighbor rules with k tending to infinity and k/n to zero satisfy them.

**Theorem (Stone, 1977).** Let $(X, Y), (X_1, Y_1), \ldots, (X_n, Y_n)$ be i.i.d. on $\mathbb{R}^d \times \mathbb{R}$ with $\mathbb{E}Y^2 < \infty$ and $m(x) = \mathbb{E}[Y \mid X = x]$, and let $m_n(x) = \sum_{i=1}^n W_{n,i}(x) Y_i$ with weights $W_{n,i}(x) = W_{n,i}(x; X_1, \ldots, X_n) \ge 0$, $\sum_i W_{n,i}(x) = 1$, measurable in all arguments. Suppose: (i) there is $c$ such that $\mathbb{E}\sum_i W_{n,i}(X)|g(X_i)| \le c\,\mathbb{E}|g(X)|$ for all $n$ and all Borel $g$ with $\mathbb{E}|g(X)| < \infty$; (ii) for every $a > 0$, $\mathbb{E}\sum_i W_{n,i}(X)\mathbf{1}[\|X_i - X\| > a] \to 0$; (iii) $\mathbb{E}\max_i W_{n,i}(X) \to 0$. Then $\mathbb{E}|m_n(X) - m(X)|^2 \to 0$ for every such distribution. In particular, the $k$-nearest-neighbor weights $W_{n,i}(x) = 1/k$ for the $k$ nearest sample points to $x$, with distance ties broken by independent uniform random labels attached to the sample points, satisfy (i)–(iii) whenever $k = k_n \to \infty$ and $k_n/n \to 0$.

## Expansion

Decompose $m_n - m$ into a bias term $\sum_i W_{n,i}(X)(m(X_i) - m(X))$ and a variance term $\sum_i W_{n,i}(X)(Y_i - m(X_i))$. For the bias, approximate $m$ in $L^2$ by a continuous function with compact support: condition (i) controls the approximation error uniformly in $n$, and (ii) handles the continuous function. For the variance, truncate $Y$ at a level $M$: for the bounded part, conditional independence gives $\mathbb{E}\sum_i W_{n,i}^2\sigma_M^2(X_i) \le M^2\,\mathbb{E}\max_i W_{n,i}$, which tends to zero by (iii); the tail part is controlled by (i) applied to $g = \mathbb{E}[(Y - Y_M)^2 \mid X]$. For $k$-NN, (iii) is immediate, (ii) follows from $k/n \to 0$, and (i) is Stone's geometric lemma: in $\mathbb{R}^d$ any point is among the $k$ nearest neighbors (with random tie-breaking, in expectation) of at most $k\gamma_d$ sample points, where $\gamma_d$ is the number of cones of half-angle $\pi/6$ needed to cover $\mathbb{R}^d$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bias–variance decomposition of local averaging estimates and $L^2$ approximation by continuous compactly supported functions.
- Truncation of the response to handle unbounded and heteroskedastic noise.
- Stone's cone-covering lemma bounding how often a point is a $k$-nearest neighbor, with randomized tie-breaking.

## Depends on

- [The Bayes classifier is optimal](../../supervised-learning/bayes-classifier/is-bayes-estimator.md)

## Proof depends on

- [The Bayes classifier is optimal](../../supervised-learning/bayes-classifier/is-bayes-estimator.md)
- [Finite-sample bound for the 1-nearest-neighbor rule](../finite-sample-bound-for-the-1-nearest-neighbor-rule.md)

## Sources

- C. J. Stone, "Consistent nonparametric regression", The Annals of Statistics 5(4) (1977), 595–620, [doi:10.1214/aos/1176343886](https://doi.org/10.1214/aos/1176343886) (main consistency theorem for weight functions and its nearest-neighbor corollary).
