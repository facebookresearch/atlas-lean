# Bandit linear optimization via self-concordant barriers

Abernethy, Hazan and Rakhlin gave the first efficient algorithm for adversarial bandit linear optimization over a convex body with regret of order square root of T, using follow-the-regularized-leader with a self-concordant barrier and sampling from its Dikin ellipsoid.

**Theorem (Abernethy–Hazan–Rakhlin, 2012).** Let $\mathcal{K} \subset \mathbb{R}^n$ be a compact convex set with nonempty interior and $\mathcal{R}$ a $\vartheta$-self-concordant barrier for $\mathcal{K}$. In each round $t = 1, \ldots, T$ an oblivious adversary chooses $f_t \in \mathbb{R}^n$ with $|\langle f_t, x \rangle| \le 1$ for all $x \in \mathcal{K}$; the learner plays $y_t \in \mathcal{K}$ and observes only the scalar $\langle f_t, y_t \rangle$. Assume the learner can evaluate the gradient and Hessian of $\mathcal{R}$ and can compute the minimizer of $\eta\langle g, x \rangle + \mathcal{R}(x)$ over the interior of $\mathcal{K}$ (to sufficient numerical accuracy). Then the algorithm SCRiBLe, which plays $y_t = x_t \pm \lambda_i^{-1/2}e_i$ for a uniformly random eigenvector $e_i$ (eigenvalue $\lambda_i$) of $\nabla^2\mathcal{R}(x_t)$ and random sign, with $x_{t+1} = \arg\min_x \eta\sum_{s \le t}\langle \tilde f_s, x \rangle + \mathcal{R}(x)$ for the unbiased estimates $\tilde f_s = n\langle f_s, y_s \rangle(\pm\lambda_i^{1/2}e_i)$, satisfies for every $u \in \mathcal{K}$

$$
\mathbb{E}\sum_{t=1}^T \langle f_t, y_t \rangle - \sum_{t=1}^T\langle f_t, u \rangle \le 16\,n\sqrt{\vartheta T\ln T}
$$

for every $T \ge 2$ with $T \ge 8\vartheta\ln T$, with $\eta = \sqrt{\vartheta\ln T}/(4n\sqrt T)$. (For $T = 1$ this tuning gives $\eta = 0$ and the displayed bound would be $0$, which is false in general; there the regret is only bounded by the trivial $2T = 2$, since $|\langle f_t, x\rangle| \le 1$ on $\mathcal{K}$.)

## Expansion

The played point lies on the boundary of the Dikin ellipsoid $\{y : \|y - x_t\|_{\nabla^2\mathcal{R}(x_t)} \le 1\}$, which is contained in $\mathcal{K}$ by self-concordance, so $y_t$ is feasible. The estimate $\tilde f_t$ is unbiased for $f_t$, and its local dual norm $\|\tilde f_t\|^2_{\nabla^{-2}\mathcal{R}(x_t)} \le n^2$. The FTRL regret bound with a self-concordant regularizer, using local norms, gives $\frac{\mathcal{R}(u) - \mathcal{R}(x_1)}{\eta} + \eta\sum_t\|\tilde f_t\|_{x_t,*}^2$. For comparators near the boundary, compare with $u' = (1 - 1/T)u + x_1/T$, for which $\mathcal{R}(u') - \mathcal{R}(x_1) \le \vartheta\ln T$, losing at most $O(1)$ in loss; optimizing $\eta$ gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Self-concordant barriers, Dikin ellipsoids and the bound $\mathcal{R}(u') - \mathcal{R}(x_1) \le \vartheta\ln T$ for shrunken comparators.
- Follow-the-regularized-leader with local-norm regret bounds.
- Unbiased one-point loss estimation from eigen-directions of the barrier Hessian.

## Depends on

- [Follow the regularized leader](../../../online-learning-and-boosting/online-convex-optimization-algorithms/follow-the-regularized-leader.md)

## Proof depends on

- [Follow the regularized leader](../../../online-learning-and-boosting/online-convex-optimization-algorithms/follow-the-regularized-leader.md)

## Sources

- J. D. Abernethy, E. Hazan and A. Rakhlin, "Interior-point methods for full-information and bandit online learning", IEEE Transactions on Information Theory 58(7) (2012), 4164–4175, [doi:10.1109/TIT.2012.2192096](https://doi.org/10.1109/TIT.2012.2192096) (regret theorem for SCRiBLe).
