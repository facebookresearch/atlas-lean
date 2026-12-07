# Additive and derivative martingales of branching Brownian motion

The additive martingales $W_\beta(t)$ track exponential sums of particle positions in branching Brownian motion, and differentiating $-W_\beta(t)$ at the critical parameter $\beta_c = \sqrt{2}$ defines the critical derivative martingale $Z(t)$.

Let $(X_u(t))_{u \in \mathcal{N}(t)}$ be standard one-dimensional binary branching Brownian motion. For every real parameter $\beta \in \mathbb{R}$, the **additive (McKean) martingale** is the positive adapted process

$$
W_\beta(t) = \sum_{u \in \mathcal{N}(t)} \exp\!\left(\beta X_u(t) - \left(1 + \frac{\beta^2}{2}\right) t\right) \qquad (t \ge 0).
$$

Differentiating $-W_\beta(t)$ with respect to $\beta$ at the critical inverse temperature $\beta_c = \sqrt{2}$ (where $1 + \beta_c^2 / 2 = 2 = \sqrt{2}\,\beta_c$) defines the **critical derivative martingale**

$$
Z(t) = -\left.\frac{\partial W_\beta(t)}{\partial \beta}\right|_{\beta = \sqrt{2}} = \sum_{u \in \mathcal{N}(t)} \bigl(\sqrt{2}\,t - X_u(t)\bigr)\,\exp\!\left(\sqrt{2}\bigl(X_u(t) - \sqrt{2}\,t\bigr)\right) \qquad (t \ge 0).
$$

## Remarks

Both $(W_\beta(t))_{t \ge 0}$ (with $\mathbb{E}[W_\beta(t)] = 1$) and $(Z(t))_{t \ge 0}$ (with $\mathbb{E}[Z(t)] = 0$) are martingales with respect to the natural branching filtration $(\mathcal{F}_t)_{t \ge 0}$.

## Depends on

- [One-dimensional binary branching Brownian motion](branching-brownian-motion.md)

## Proof depends on

- [One-dimensional binary branching Brownian motion](branching-brownian-motion.md)

## Sources

- S. P. Lalley and T. Sellke, *A conditional limit theorem for the frontier of a branching Brownian motion*, Ann. Probab. 15(3) (1987), 1052–1061, [Project Euclid](https://doi.org/10.1214/aop/1176992080).
- A. Bovier, *Gaussian Processes on Trees: From Spin Glasses to Branching Brownian Motion*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
