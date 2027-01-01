# SPIDER: near-optimal nonconvex stochastic first-order optimization

The SPIDER path-integrated gradient estimator with capped normalized steps, returning a uniformly random iterate, reaches expected gradient norm of order epsilon on a smooth nonconvex objective with of order sigma epsilon^{-3} stochastic gradients, optimal for finite sums.

**Theorem (SPIDER for nonconvex stochastic optimization).** Let $f(x) = \mathbb{E}_i[f_i(x)]$ with $\Delta = f(x_0) - \inf f < \infty$, where the component gradients are unbiased for $\nabla f$, have averaged $L$-Lipschitz gradients with $L > 0$, $\mathbb{E}_i\|\nabla f_i(x) - \nabla f_i(y)\|^2 \le L^2 \|x - y\|^2$, and in the online case have variance $\mathbb{E}_i\|\nabla f_i(x) - \nabla f(x)\|^2 \le \sigma^2$ with $\sigma > 0$. Let $0 < \varepsilon \le 2\sigma$ and fix $n_0 \in [1, 2\sigma/\varepsilon]$. Spider-SFO, in the variant that returns a random iterate, sets

$$
S_1 = \frac{2\sigma^2}{\varepsilon^2}, \qquad S_2 = \frac{2\sigma}{\varepsilon n_0}, \qquad q = \frac{\sigma n_0}{\varepsilon}, \qquad K = \Bigl\lfloor \frac{4 L \Delta n_0}{\varepsilon^2} \Bigr\rfloor + 1 ,
$$

and assume $n_0$, $\sigma$ and $\varepsilon$ are such that $S_1$, $S_2$ and $q$ are positive integers. For $k = 0, \dots, K - 1$: if $k$ is a multiple of $q$ it sets $v_k = \nabla f_{S_1}(x_k)$, the average gradient over $S_1$ fresh samples; otherwise $v_k = \nabla f_{S_2}(x_k) - \nabla f_{S_2}(x_{k-1}) + v_{k-1}$, both averages over the same $S_2$ fresh i.i.d. samples. It then sets $x_{k+1} = x_k - \eta_k v_k$ with $\eta_k = \min\bigl\{ \frac{\varepsilon}{L n_0 \|v_k\|}, \frac{1}{2 L n_0} \bigr\}$, read as $\frac{1}{2 L n_0}$ when $v_k = 0$. The output $\tilde x$ is drawn uniformly from $x_0, \dots, x_{K-1}$, independently of the run. Then

$$
\mathbb{E}\,\|\nabla f(\tilde x)\| \le 5\varepsilon ,
$$

and the number of stochastic gradient evaluations is at most $24 L \Delta \sigma \varepsilon^{-3} + 2\sigma^2 \varepsilon^{-2} + 6 \sigma n_0^{-1} \varepsilon^{-1}$, counting $S_1$ at every checkpoint and $2 S_2$ at every other step. In the finite-sum case $f = \frac1n \sum_{i=1}^n f_i$, with full gradients at the checkpoints and the source's parameters for that case, the cost is $O(n + L\Delta \sqrt n \, \varepsilon^{-2})$. Conversely, for $2 \le n \le O(\Delta^2 L^2 \varepsilon^{-4})$, every algorithm that queries component gradients needs $\Omega(L \Delta \sqrt n \, \varepsilon^{-2})$ of them in the worst case over such finite sums to find a point with $\|\nabla f(x)\| \le \varepsilon$.

## Expansion

Within an epoch the signed error $v_k - \nabla f(x_k)$ is a martingale whose increments have conditional second moment at most $\varepsilon^2 / (n_0^2 S_2)$, because no step is longer than $\varepsilon / (L n_0)$; hence $\mathbb{E}\|v_k - \nabla f(x_k)\|^2 \le \varepsilon^2$ for every $k$. Since $\eta_k \le 1/(2L)$, smoothness gives $f(x_{k+1}) \le f(x_k) - \eta_k \bigl( \frac14 \|v_k\|^2 - \frac12 \|v_k - \nabla f(x_k)\|^2 \bigr)$, and $\eta_k \|v_k\|^2 \ge (\varepsilon \|v_k\| - \varepsilon^2/2) / (L n_0)$. Summing over the $K \ge 4 L \Delta n_0 / \varepsilon^2$ steps bounds the average of $\mathbb{E}\|v_k\|$ by $\frac52 \varepsilon$, so $\mathbb{E}\|\nabla f(\tilde x)\| \le \frac72 \varepsilon$.

For comparison, the first-hit variant tests $k = 0, \dots, K$ in turn. It returns $x_k$ if $\|v_k\| \le 2\varepsilon$. Otherwise, for $k < K$, it takes the normalized step $x_{k+1} = x_k - \frac{\varepsilon}{L n_0} \frac{v_k}{\|v_k\|}$, and it returns $x_K$ if no test succeeds. The bound $5\varepsilon$ on the expected gradient norm does not hold for this variant: the bound on the estimator's error at a fixed index does not transfer to the random index at which it stops, and a rare outlier in the samples can make it stop where the gradient is large. For example, let $L = \sigma = \varepsilon = n_0 = 1$, so that $q = 1$ and $S_1 = 2$. Let $f(x) = x^2/2$ for $x \le 10$ and $f(x) = 10x - 50$ for $x > 10$, start at $x_0 = 1010$, and let each component gradient be $f'(x)$ plus independent noise, equal to $-20$ with probability $\frac{1}{401}$ and to $\frac{1}{20}$ otherwise. With probability above $0.99$ the variant stops at a point where the gradient is $10$, so the expected gradient norm at its output is above $9.9$, not at most $5$.

The condition $\sigma > 0$ is needed for the parameters to be defined; for $\sigma = 0$ the problem is deterministic and gradient descent applies. The lower bound uses a finite-sum version of the zero-chain construction. Pages needed: the path-integrated estimator and its martingale variance bound, the descent lemma for capped normalized steps, the averaging over a random iterate, and the finite-sum lower-bound construction.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Sources

- C. Fang, C. J. Li, Z. Lin and T. Zhang, *SPIDER: near-optimal non-convex optimization via stochastic path-integrated differential estimator*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 2018; numbering of arXiv:1807.01695v2, Algorithm 1, parameters (3.4) and Theorems 1, 2 and 3. <https://arxiv.org/abs/1807.01695v2>
