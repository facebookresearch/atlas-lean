# Non-self-sustaining threshold raises mean yield

This page considers bang-bang (constant-escapement) harvesting of a single population in a randomly fluctuating environment. The threshold is a level that noise can push the population below. The page compares the expected steady-state yield of this policy with the yield of the same policy in the averaged deterministic model.

**Model.** A population with pre-harvest size $Y_t$ is harvested by the bang-bang policy $h_w(y)=(y-w)^+$ with threshold $w>0$, where $z^+=\max(z,0)$. This leaves the escapement $u_w(y)=y-h_w(y)$. The population then reproduces in a random environment $\xi_{t+1}$ (i.i.d.):

$$Y_{t+1}=u_w(Y_t)\,f\big(u_w(Y_t),\xi_{t+1}\big),$$

where $f(x,\xi)$ is the per-capita reproduction factor at escapement $x$ in environment $\xi$. Let $\bar f(x)=\mathbb{E}f(x,\xi_1)$, $\bar F(x)=x\bar f(x)$ and $\bar G(x)=\bar F(x)-x$. In the averaged deterministic model $x_{t+1}=x_t\bar f(x_t)$, the policy $h_w$ has the equilibrium (nominal) yield $\bar G(w)$. When $Y_t$ converges to a stationary law with $Y_\infty$ distributed by it, the long-run average and expected yields both converge to the **expected steady-state yield** $\mathbb{E}h_w(Y_\infty)$. Call $x$ self-sustaining if $\mathbb P(f(x,\xi_1)\ge1)=1$. Let $r_s=\max\{x:\mathbb P(f(x,\xi_1)\ge1)=1\}$ be the largest self-sustaining level. $\bar G$ is unimodal when it increases up to its single maximum and decreases after it.

**Proposition.** If $w$ is not self-sustaining, every level in $[0,r_s]$ is self-sustaining, and $\bar G$ is unimodal with its maximum at a self-sustaining level, then $\mathbb{E}h_w(Y_\infty)>\bar G(w)$: the stochastic expected yield of $h_w$ strictly exceeds its deterministic nominal yield.

(The source's statement of this proposition prints $\overline G(x)=x\overline F(x)-x$. The page uses the source's own definition $\overline G(x)=\overline F(x)-x$, which its proof uses.)

## Sources

- Alexandru Hening, "Coexistence, extinction, and optimal harvesting in discrete-time stochastic population models", arXiv:1911.08398 (2019), Section 3, subsection "Bang-bang threshold harvesting", second proposition, <https://doi.org/10.48550/arXiv.1911.08398>.
