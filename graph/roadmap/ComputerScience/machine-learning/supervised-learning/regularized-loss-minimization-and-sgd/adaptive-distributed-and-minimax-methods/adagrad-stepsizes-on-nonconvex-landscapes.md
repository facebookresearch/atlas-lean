# AdaGrad-Norm step sizes on nonconvex landscapes

Stochastic gradient descent with AdaGrad-Norm step sizes finds points of smooth nonconvex objectives whose squared gradient norm is of order about 1/sqrt(N) with high probability, for every choice of its two parameters and without tuning to the smoothness or the noise.

**Theorem (AdaGrad-Norm on nonconvex landscapes).** Let $F : \mathbb{R}^d \to \mathbb{R}$ have $L$-Lipschitz gradient and $F^* = \inf F > -\infty$. Let $G(x_k, \xi_k)$ be stochastic gradients in which $\xi_k$ is drawn afresh, independently of $\xi_0, \dots, \xi_{k-1}$ and $x_k$, with $\mathbb{E}_{\xi_k} G(x_k, \xi_k) = \nabla F(x_k)$ conditionally on $\xi_0, \dots, \xi_{k-1}$, $\mathbb{E}_{\xi_k}\|G(x_k, \xi_k) - \nabla F(x_k)\|^2 \le \sigma^2$, and $\|\nabla F(x)\|^2 \le \gamma^2$ for all $x$, where $\sigma, \gamma \ge 0$. AdaGrad-Norm starts from $x_0$, $b_0 > 0$ and $\eta > 0$ and sets

$$
b_j^2 = b_{j-1}^2 + \|G(x_{j-1}, \xi_{j-1})\|^2, \qquad x_j = x_{j-1} - \frac{\eta}{b_j} G(x_{j-1}, \xi_{j-1}) \qquad (j \ge 1).
$$

Let $N \ge 1$, $\delta \in (0, 1)$ and

$$
Q = \frac{F(x_0) - F^*}{\eta} + \frac{4\sigma + \eta L}{2} \log\Bigl( \frac{20 N (\gamma^2 + \sigma^2)}{b_0^2} + 10 \Bigr) .
$$

Then with probability at least $1 - \delta$,

$$
\min_{0 \le \ell \le N-1} \|\nabla F(x_\ell)\|^2 \le \Bigl( \frac{2 b_0}{N} + \frac{4 (\gamma + \sigma)}{\sqrt N} \Bigr) \frac{Q}{\delta^{3/2}} .
$$

The logarithm is at least $\log 10$, so the bound is a uniform finite-$N$ inequality, of order $\log(N)/\sqrt N$ for fixed parameters. In the deterministic case $G = \nabla F$, if $b_0 \ge \eta L$ then $\min_{1 \le j \le N} \|\nabla F(x_j)\|^2 \le \varepsilon$ as soon as $N \ge 1 + \bigl\lceil \frac{1}{\varepsilon} \bigl( \frac{4 (F(x_0) - F^*)^2}{\eta^2} + \frac{2 b_0 (F(x_0) - F^*)}{\eta} \bigr) \bigr\rceil$, and if $b_0 < \eta L$ an explicit bound of the same order in $1/\varepsilon$ holds with an extra factor involving $\log(\eta L / b_0)$.

## Expansion

The difficulty is the correlation between the step size $\eta/b_j$ and the current stochastic gradient; the proof replaces $b_j$ by a proxy built from $b_{j-1}$, $\|\nabla F(x_{j-1})\|$ and $\sigma$ that is independent of $\xi_{j-1}$, and bounds the error of this substitution. A telescoping argument on $\log b_N^2$, which produces the logarithm in $Q$, Markov's inequality and Hölder's inequality then give the high-probability rate. Pages needed: the descent lemma for $L$-smooth functions, the decorrelation proxy and its error bound, the logarithmic sum inequality for $\sum \|G_j\|^2 / b_{j+1}^2$, and the deterministic two-phase analysis.

## Depends on

- [AdaGrad-Norm: data-dependent regret $\sqrt2\, D \sqrt{\varepsilon + \sum \|g_t\|^2}$ without knowing G or T](../../../online-learning-and-boosting/online-convex-optimization-algorithms/adagrad-norm-regret.md)

## Proof depends on

- [AdaGrad-Norm: data-dependent regret $\sqrt2\, D \sqrt{\varepsilon + \sum \|g_t\|^2}$ without knowing G or T](../../../online-learning-and-boosting/online-convex-optimization-algorithms/adagrad-norm-regret.md)

## Sources

- R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp convergence over nonconvex landscapes*, Journal of Machine Learning Research 21(219), 1-30, 2020, Theorems 2.1 and 2.2, with numbering as in arXiv:1806.01811v8. [jmlr.org](https://jmlr.org/papers/v21/18-352.html)
