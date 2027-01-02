# SGD generalizes better than full-batch gradient descent in stochastic convex optimization

In stochastic convex optimization, full-batch gradient descent can overfit with $\Omega(1)$ generalization error after the same number of steps that suffices for SGD, and needs $\Omega(1/\varepsilon^4)$ iterations to match SGD.

Consider stochastic convex optimization over the Euclidean unit ball $\mathcal{W} \subseteq \mathbb{R}^d$ with instance losses $f(w, z)$ convex and $1$-Lipschitz in $w$ and $f(0, z) \in [0,1]$; $F(w) = \mathbb{E}_{z \sim \mathcal{D}}f(w, z)$ and $F_S$ is the empirical risk on $n$ i.i.d. instances. Full-batch gradient descent starts at $w_1 = 0$, iterates $w_{t+1} = \Pi_{\mathcal{W}}(w_t - \eta\nabla F_S(w_t))$ (with a fixed subgradient oracle whose outputs have norm at most $1$; at the boundary of the ball a function that is only Lipschitz on the ball also has subgradients of larger norm) and outputs $w^{\mathrm{GD}}_S = \frac1T\sum_{t \le T}w_t$; one-pass SGD uses one fresh instance per step, with subgradients of norm at most $1$, and averages its iterates.

**Theorem (Amir-Koren-Livni).** (i) One-pass SGD with $T = n$ steps and step size $\eta = 1/\sqrt n$ satisfies $\mathbb{E}F(\bar w^{\mathrm{SGD}}) - \min_{\mathcal{W}}F = O(1/\sqrt n)$. (ii) For every $\eta > 0$, $T \ge 1$ and $n \ge 1$, and every dimension $d \ge T2^{n+5} + 20\eta^2T^2$, there exist a convex Lipschitz loss $f$ and a distribution $\mathcal{D}$ (both depending on $\eta, T, n$) such that

$$
\mathbb{E}_{S \sim \mathcal{D}^n}F(w^{\mathrm{GD}}_S) \ge \min_{\mathcal{W}}F + c\min\Big\{ \eta\sqrt T + \frac{1}{\eta T},\ 1 \Big\}
$$

for an absolute constant $c > 0$. Hence with $\eta = 1/\sqrt T$ and $T = n = \Theta(1/\varepsilon^2)$ GD has excess risk $\Omega(1)$, and for every step size GD needs $T = \Omega(1/\varepsilon^4)$ iterations to reach excess risk $\varepsilon$. (iii) An analogous lower bound holds for GD run on $\lambda$-regularized empirical objectives, for every $\lambda > 0$ and dimension $d \ge T2^{n+5}n$.

## Expansion

The lower-bound instance combines a nonsmooth convex function whose subgradients drive full-batch iterates along coordinates that are uninformative about the population, with a feature construction ensuring that empirical gradients reveal sample-specific directions; gradient descent on the empirical risk accumulates a component correlated with the sample that does not generalize, while in one-pass SGD the subgradient at the fresh example has, before projection, conditional mean in the population subdifferential at the current iterate. The $1/\varepsilon^4$ threshold matches the uniform-stability bound $\eta\sqrt{T} + \eta T/n$ for gradient descent on nonsmooth losses. A good expansion adds pages for the overfitting construction and the matching stability upper bound.

## Depends on

- [SGD rates and learnability of convex-Lipschitz-bounded problems](../sgd-rates-and-learnability-of-convex-lipschitz-bounded-probl.md)
- [Projected stochastic gradient descent for convex Lipschitz learning problems](../../../supervised-learning/regularized-loss-minimization-and-sgd/projected-sgd-for-convex-lipschitz-learning.md)

## Proof depends on

- [ERM sample complexity in stochastic convex optimization grows with dimension](erm-dimension-dependence-stochastic-convex.md)
- [SGD rates and learnability of convex-Lipschitz-bounded problems](../sgd-rates-and-learnability-of-convex-lipschitz-bounded-probl.md)

## Sources

- Idan Amir, Tomer Koren, Roi Livni, *SGD generalizes better than GD (and regularization doesn't help)*, Proceedings of the 34th Conference on Learning Theory, PMLR 134 (2021), Theorems 1 and 2 (separation between SGD and GD; regularization does not help). [https://proceedings.mlr.press/v134/amir21a.html](https://proceedings.mlr.press/v134/amir21a.html)
