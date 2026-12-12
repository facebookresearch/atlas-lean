# Constant-step averaged SGD achieves the O(1/n) rate for least squares

Averaged stochastic gradient descent with a constant step size attains the $O(1/n)$ excess risk for least-squares regression, with no strong-convexity assumption.

**Theorem (constant-step averaged SGD for least squares).** Let $(x_n, y_n)_{n \ge 1}$ be i.i.d. in $\mathbb{R}^d \times \mathbb{R}$ with $\|x_n\| \le R$ almost surely for some $R > 0$, let $f(\theta) = \tfrac12 \mathbb{E}\bigl[ (y - \langle \theta, x \rangle)^2 \bigr]$ be finite, with a minimizer $\theta^*$, and assume the residual $\varepsilon = y - \langle \theta^*, x \rangle$ satisfies $\mathbb{E}[\varepsilon^2 x x^\top] \preceq \sigma^2 \, \mathbb{E}[x x^\top]$. Run least-mean-squares stochastic gradient descent

$$
\theta_n = \theta_{n-1} - \gamma \bigl( \langle \theta_{n-1}, x_n \rangle - y_n \bigr) x_n, \qquad \bar\theta_n = \frac{1}{n+1} \sum_{k=0}^{n} \theta_k ,
$$

with the constant step $\gamma = 1/(4 R^2)$. Then for every $n \ge 1$,

$$
\mathbb{E}\bigl[ f(\bar\theta_n) \bigr] - f(\theta^*) \le \frac{2}{n} \Bigl( \sigma \sqrt{d} + R \, \|\theta_0 - \theta^*\| \Bigr)^2 .
$$

No lower bound on the eigenvalues of $\mathbb{E}[x x^\top]$ is assumed. For logistic regression, a variant that takes constant-step online Newton steps around averaged support points attains the same $O(1/n)$ rate under self-concordance.

## Expansion

The proof decomposes the averaged iterate error into a bias term driven by $\theta_0 - \theta^*$ and a variance term driven by the noise, both evolving by the same linear random operator $I - \gamma x_n x_n^\top$, and bounds each via the expectation of products of such operators, using $\gamma R^2 \le 1/4$ to ensure nonexpansion in expectation in every eigendirection of $\mathbb{E}[x x^\top]$, strict where the eigenvalue is positive. Pages needed: the bias–variance decomposition of averaged LMS, the semi-contraction lemma for random rank-one operators, the variance bound $\sigma^2 d / n$, and the bias bound $R^2 \|\theta_0 - \theta^*\|^2 / n$.

## Depends on

- [Least-squares estimates exist](../../least-squares-ridge-and-lasso-regression/exists-normal.md)

## Proof depends on

- [Least-squares estimates exist](../../least-squares-ridge-and-lasso-regression/exists-normal.md)

## Sources

- F. Bach and E. Moulines, *Non-strongly-convex smooth stochastic approximation with convergence rate O(1/n)*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013), 2013; numbering of arXiv:1306.2119v1, Theorem 1. <https://arxiv.org/abs/1306.2119v1>
