# SPIDER: near-optimal nonconvex stochastic first-order optimization

The SPIDER path-integrated gradient estimator with normalized steps and a stopping test finds an epsilon-stationary point of a smooth nonconvex objective with of order sigma epsilon^{-3} stochastic gradients, optimal for finite sums.

**Theorem (SPIDER for nonconvex stochastic optimization).** Let $f(x) = \mathbb{E}_i[f_i(x)]$ with $\Delta = f(x_0) - \inf f < \infty$, where the component gradients are unbiased for $\nabla f$, have averaged $L$-Lipschitz gradients, $\mathbb{E}_i\|\nabla f_i(x) - \nabla f_i(y)\|^2 \le L^2 \|x - y\|^2$, and in the online case have variance $\mathbb{E}_i\|\nabla f_i(x) - \nabla f(x)\|^2 \le \sigma^2$ with $\sigma > 0$. Let $0 < \varepsilon \le 2\sigma$ and fix $n_0 \in [1, 2\sigma/\varepsilon]$. Spider-SFO (Option I) sets

$$
S_1 = \frac{2\sigma^2}{\varepsilon^2}, \qquad S_2 = \frac{2\sigma}{\varepsilon n_0}, \qquad \eta = \frac{\varepsilon}{L n_0}, \qquad q = \frac{\sigma n_0}{\varepsilon}, \qquad K = \Bigl\lfloor \frac{4 L \Delta n_0}{\varepsilon^2} \Bigr\rfloor + 1 ,
$$

and assume $n_0$, $\sigma$ and $\varepsilon$ are such that $S_1$, $S_2$ and $q$ are positive integers. For $k = 0, \dots, K$: if $k$ is a multiple of $q$ it sets $v_k = \nabla f_{S_1}(x_k)$, the average gradient over $S_1$ fresh samples; otherwise $v_k = \nabla f_{S_2}(x_k) - \nabla f_{S_2}(x_{k-1}) + v_{k-1}$ over $S_2$ fresh samples. If $\|v_k\| \le 2\varepsilon$ it returns $\tilde x = x_k$; otherwise it sets $x_{k+1} = x_k - \eta \, v_k / \|v_k\|$. If the loop ends without returning, the output is $\tilde x = x_K$. Then

$$
\mathbb{E}\,\|\nabla f(\tilde x)\| \le 5\varepsilon ,
$$

and the number of stochastic gradient evaluations is at most $16 L \Delta \sigma \varepsilon^{-3} + 2\sigma^2 \varepsilon^{-2} + 4 \sigma n_0^{-1} \varepsilon^{-1}$. In the finite-sum case $f = \frac1n \sum_{i=1}^n f_i$, with full gradients at the checkpoints and the source's parameters for that case, the cost is $O(n + L\Delta \sqrt n \, \varepsilon^{-2})$. Conversely, for $2 \le n \le O(\Delta^2 L^2 \varepsilon^{-4})$, every algorithm that queries component gradients needs $\Omega(L \Delta \sqrt n \, \varepsilon^{-2})$ of them in the worst case over such finite sums to find a point with $\|\nabla f(x)\| \le \varepsilon$.

## Expansion

The estimator error $\mathbb{E}\|v_k - \nabla f(x_k)\|^2$ is a martingale whose increments are bounded by $L^2 \eta^2 / S_2$ thanks to the normalized steps, so it stays of order $\varepsilon^2$ over an epoch; while $\|v_k\| > 2\varepsilon$ each normalized step decreases $f$ by order $\eta\varepsilon$, so the stopping test fires within $K$ steps, and at the returned point the estimator and the gradient differ by order $\varepsilon$. The condition $\sigma > 0$ is needed for the parameters to be defined; for $\sigma = 0$ the problem is deterministic and gradient descent applies. The lower bound uses a finite-sum version of the zero-chain construction. Pages needed: the path-integrated estimator and its martingale variance bound, the descent lemma for normalized steps, the stopping-rule analysis, and the finite-sum lower-bound construction.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Sources

- C. Fang, C. J. Li, Z. Lin and T. Zhang, *SPIDER: near-optimal non-convex optimization via stochastic path-integrated differential estimator*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 2018; numbering of arXiv:1807.01695v2, Algorithm 1, parameters (3.4) and Theorems 1, 2 and 3. <https://arxiv.org/abs/1807.01695v2>
