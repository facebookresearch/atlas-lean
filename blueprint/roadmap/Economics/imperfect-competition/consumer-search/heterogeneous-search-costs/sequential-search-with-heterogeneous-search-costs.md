# Sequential search market with heterogeneous search costs

There are infinitely many firms and consumers, one consumer per firm. Firms produce horizontally differentiated
products at constant marginal cost $r$ and set prices simultaneously. Consumer $\ell$ gets $\varepsilon_{i\ell} - p_i$ from
buying product $i$ at price $p_i$ and $0$ otherwise. The match values $\varepsilon_{i\ell}$ are independent across consumers
and products, privately observed, with distribution function $F$ on $[0, \bar\varepsilon]$, $\bar\varepsilon > r$, whose
density $f$ is differentiable and for which $1 - F$ is log-concave. Consumers search sequentially, learning a product's
match value and price by visiting it, and a consumer who searches $n$ times pays $n c_\ell$; the search costs $c_\ell$ are
independent across consumers with a differentiable distribution function $G$ on $[\underline c, \bar c]$, with density
$g$. Consumers hold correct beliefs about the equilibrium price and do not observe a deviation before searching.

For $c \in [0, \mathbb{E}[\varepsilon]]$ let $\hat x(c)$ be the solution of

$$\int_x^{\bar\varepsilon} (\varepsilon - x)\,f(\varepsilon)\,d\varepsilon = c$$

in $x \in [0, \bar\varepsilon]$, unique because the left-hand side decreases strictly from $\mathbb{E}[\varepsilon]$ to $0$; a
consumer with search cost $c$ who expects every firm to charge $p^*$ stops at the first product with
$\varepsilon - p > \hat x(c) - p^*$. A consumer participates exactly when $c \le \tilde c(p^*) = \int_{p^*}^{\bar\varepsilon}(\varepsilon - p^*)\,f(\varepsilon)\,d\varepsilon$,
and $c_0(p^*) = \min\{\bar c, \tilde c(p^*)\}$. A firm charging $p_i$ while all others charge $p^*$ earns
$\pi(p_i; p^*) = (p_i - r)\,D(p_i, p^*)$, with demand

$$D(p_i, p^*) = \int_{\underline c}^{c_0(p^*)} \frac{1 - F(\hat x(c) + p_i - p^*)}{1 - F(\hat x(c))}\,g(c)\,dc \quad (p_i < p^*), \qquad
D(p_i, p^*) = \int_{\max\{\underline c, \hat c(p_i)\}}^{c_0(p^*)} \frac{1 - F(\hat x(c) + p_i - p^*)}{1 - F(\hat x(c))}\,g(c)\,dc \quad (p_i \ge p^*),$$

where $\hat c(p_i)$ solves $\hat x(c) + p_i - p^* = \bar\varepsilon$. A *symmetric Nash equilibrium* is a price $p^*$ that
maximizes $\pi(\cdot\,; p^*)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. L. Moraga-González, Z. Sándor and M. R. Wildenbeest, "Prices and heterogeneous search costs", *RAND Journal of Economics* 48(1):125–146, 2017, <https://doi.org/10.1111/1756-2171.12170>, Section 2 (the model, p. 129) and Section 3 (the reservation value $\hat x(c)$ from equation (1), the
  stopping probability (2), the participation threshold (3) and $c_0$, profit (4) and demand (5)), pp. 129–131.
