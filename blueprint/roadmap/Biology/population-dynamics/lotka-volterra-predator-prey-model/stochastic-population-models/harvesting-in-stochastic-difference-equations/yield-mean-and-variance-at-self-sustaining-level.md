# Yield mean and variance at self-sustaining level

This page considers bang-bang (constant-escapement) harvesting of a single population in a randomly fluctuating environment. The threshold is a level that noise can never push the population below. The page asks for the mean and the variance of the steady-state yield of this policy.

**Model.** A population with pre-harvest size $Y_t$ is harvested by the bang-bang policy $h_w(y)=(y-w)^+$ with threshold $w>0$, where $z^+=\max(z,0)$. This leaves the escapement $u_w(y)=y-h_w(y)$. The population then reproduces in a random environment $\xi_{t+1}$ (i.i.d.):

$$Y_{t+1}=u_w(Y_t)\,f\big(u_w(Y_t),\xi_{t+1}\big),$$

where $f(x,\xi)$ is the per-capita reproduction factor at escapement $x$ in environment $\xi$. Let $\bar f(x)=\mathbb{E}f(x,\xi_1)$, $\bar F(x)=x\bar f(x)$ and $\bar G(x)=\bar F(x)-x$. In the averaged deterministic model $x_{t+1}=x_t\bar f(x_t)$, the policy $h_w$ has the equilibrium yield $\bar G(w)$. When $Y_t$ converges to a stationary law with $Y_\infty$ distributed by it, the long-run average and expected yields both converge to the **expected steady-state yield** $\mathbb{E}h_w(Y_\infty)$. A level $x$ is self-sustaining if $\mathbb P(f(x,\xi_1)\ge1)=1$.

**Proposition.** For $h_w(y)=(y-w)^+$ with $w$ self-sustaining, $\mathbb{E}h_w(Y_\infty)=\bar G(w)$, with variance $w^2\,\mathbb{E}\big[f(w,\xi_1)^2-\bar f(w)^2\big]$ (positive unless $f(w,\xi_1)$ is almost surely constant).

## Expansion

Even when the mean is preserved, the yield becomes variable.

## Sources

- Alexandru Hening, "Coexistence, extinction, and optimal harvesting in discrete-time stochastic population models", arXiv:1911.08398 (2019), Section 3, subsection "Bang-bang threshold harvesting", first proposition, <https://doi.org/10.48550/arXiv.1911.08398>.
