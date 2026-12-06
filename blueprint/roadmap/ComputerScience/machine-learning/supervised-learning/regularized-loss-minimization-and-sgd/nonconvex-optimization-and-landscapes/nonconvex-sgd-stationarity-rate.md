# Nonconvex SGD stationarity rate for smooth objectives

For an $L$-smooth lower-bounded nonconvex objective with an unbiased stochastic gradient oracle of variance at most $\sigma^2$, constant-step SGD achieves expected squared gradient norm $O(1/\sqrt{T})$ at a randomly chosen iterate.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient ($L > 0$) and finite infimum $f^* = \inf_{x \in \mathbb{R}^d} f(x) > -\infty$. Suppose that for each $t \ge 0$ the stochastic gradient $g(x_t, \xi_t)$ satisfies, conditionally on $\xi_0, \dots, \xi_{t-1}$, unbiasedness $\mathbb{E}[g(x_t, \xi_t) \mid x_t] = \nabla f(x_t)$ and bounded variance

$$
\mathbb{E}\bigl[\|g(x_t, \xi_t) - \nabla f(x_t)\|_2^2 \mid x_t\bigr] \le \sigma^2 < \infty.
$$

Consider the stochastic gradient recursion $x_{t+1} = x_t - \gamma_t g(x_t, \xi_t)$ for $t = 0, \dots, T - 1$ ($T \ge 1$) with step sizes $0 < \gamma_t < 2 / L$, and let $R \in \{0, \dots, T - 1\}$ be drawn independently with probability proportional to $\gamma_t (1 - L \gamma_t / 2)$.

1. **General step-size bound (Theorem 2.1).** Writing $\Delta_0 = f(x_0) - f^* \ge 0$,

    $$
    \mathbb{E}\bigl[\|\nabla f(x_R)\|_2^2\bigr] \le \frac{\Delta_0 + \frac{L \sigma^2}{2} \sum_{t=0}^{T-1} \gamma_t^2}{\sum_{t=0}^{T-1} \gamma_t (1 - L \gamma_t / 2)}.
    $$

2. **Constant step size (Corollary 2.2).** For any $\tilde{D} > 0$, the constant step $\gamma = \min\{1/L, \tilde{D} / (\sigma \sqrt{T})\}$ (taking $\gamma = 1/L$ when $\sigma = 0$) gives, with $D_f^2 = 2 \Delta_0 / L$,

    $$
    \frac{1}{L} \mathbb{E}\bigl[\|\nabla f(x_R)\|_2^2\bigr] \le \frac{L D_f^2}{T} + \Bigl( \tilde{D} + \frac{D_f^2}{\tilde{D}} \Bigr) \frac{\sigma}{\sqrt{T}}.
    $$

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Pointwise unbiased stochastic gradient oracle](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/nonconvex-stochastic-gradients/pointwise-unbiased-stochastic-gradient-oracle.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Gradient norm bound for smooth lower-bounded functions](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-norm-gradient-sq-le.md)
- [Pointwise unbiased stochastic gradient oracle](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/nonconvex-stochastic-gradients/pointwise-unbiased-stochastic-gradient-oracle.md)
- [Nonconvex ABC expected smoothness](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/nonconvex-stochastic-gradients/nonconvex-abc-expected-smoothness.md)

## Expansion

When $\Delta_0 > 0$, taking $\tilde{D} = D_f$ in part 2 gives the tuned bound

$$
\mathbb{E}\bigl[\|\nabla f(x_R)\|_2^2\bigr] \le \frac{2 L \Delta_0}{T} + 2 \sigma \sqrt{\frac{2 L \Delta_0}{T}},
$$

a consequence of Corollary 2.2 rather than a statement of it.

## Sources

- S. Ghadimi and G. Lan, *Stochastic first- and zeroth-order methods for nonconvex stochastic programming*, SIAM Journal on Optimization 23(4) (2013), 2341–2368, Theorem 2.1 and Corollary 2.2. <https://doi.org/10.1137/120880811>
