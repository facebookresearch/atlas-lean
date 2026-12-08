# Expected yield at most the deterministic MSY

This page compares the expected steady-state harvest of a single harvested population in a randomly fluctuating environment with the maximum sustainable yield of its averaged deterministic model. It also asks when the two can be equal.

**Model.** A population with pre-harvest size $Y_t$ is harvested by a stationary policy $h$ with $0\le h(y)\le y$, leaving escapement $u(y)=y-h(y)$. It then reproduces in a random environment $\xi_{t+1}$ (i.i.d.):

$$Y_{t+1}=u(Y_t)\,f\big(u(Y_t),\xi_{t+1}\big),$$

where $f(x,\xi)$ is the per-capita reproduction factor at escapement $x$ in environment $\xi$. The unharvested dynamics is $X_{t+1}=X_tf(X_t,\xi_{t+1})$. Let $\bar f(x)=\mathbb{E}f(x,\xi_1)$, $\bar F(x)=x\bar f(x)$ and $\bar G(x)=\bar F(x)-x$. The averaged deterministic model $x_{t+1}=x_t\bar f(x_t)$ has equilibrium yield $\bar G(u(y))$. Its **deterministic maximum sustainable yield** is $M_{\det}=\max_x\bar G(x)=\bar G(x_1)$, where $x_1$ is a level at which $\bar G$ attains its maximum. Persistence under harvesting requires $\mathbb{E}\ln\big(u'(0)f(0,\xi_1)\big)>0$, where $u'(0)$ is the derivative of $u$ at $0$. When $Y_t$ converges to a stationary law $\pi_u$ with $Y_\infty\sim\pi_u$, the long-run average and expected yields both converge to the **expected steady-state yield** $\mathbb{E}h(Y_\infty)$. A level $x$ is self-sustaining if $\mathbb P(f(x,\xi_1)\ge1)=1$. Here $z^+=\max(z,0)$.

**Theorem.** For every stationary policy, $\mathbb{E}h(Y_\infty)\le M_{\det}$. If $\mathbb{E}Y_\infty<\infty$, equality holds exactly when $\bar G\big(u(Y_\infty)\big)=M_{\det}$ almost surely. When $x_1$ is the only maximizer of $\bar G$, this means that the escapement $u(Y_\infty)$ equals $x_1$ almost surely. Equality is reached when (i) the unharvested dynamics can reach levels $\ge x_1$, (ii) the policy is bang-bang with threshold $x_1$, $h^*(y)=(y-x_1)^+$, and (iii) $x_1$ is self-sustaining (once reached, noise never pushes the population below it).

(The source states (i)–(iii) as the only way to reach equality. They are sufficient but not necessary. In the deterministic case $f(x,\xi)=2/(1+x)$, the proportional policy $h(y)=(1-1/\sqrt2)\,y$ also keeps $u(Y_\infty)=x_1=\sqrt2-1$ and reaches $M_{\det}=3-2\sqrt2$. So the page states the equality condition that the source's proof derives, namely that the law of $u(Y_\infty)$ is the point mass at $x_1$.)

## Expansion

At stationarity $Y_\infty$ and $u(Y_\infty)f(u(Y_\infty),\xi_1)$ have the same law, with $\xi_1$ independent of $Y_\infty$, so

$$\mathbb{E}h(Y_\infty)=\mathbb{E}Y_\infty-\mathbb{E}u(Y_\infty)=\mathbb{E}\,\bar G\big(u(Y_\infty)\big)\le\max\bar G=M_{\det},$$

with equality only if $\bar G(u(Y_\infty))=M_{\det}$ almost surely. The bang-bang policy $h^*$ with a reachable, self-sustaining threshold $x_1$ achieves this. Once the return reaches $x_1$, the escapement stays at $x_1$, because $x_1f(x_1,\xi_1)\ge x_1$ almost surely.

## Sources

- Alexandru Hening, "Coexistence, extinction, and optimal harvesting in discrete-time stochastic population models", arXiv:1911.08398 (2019), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.1911.08398>.
