# Noise strictly lowers constant-effort yield

This page asks how environmental noise changes the long-run expected harvest of a constant-effort policy. Such a policy removes the same fraction of the pre-harvest population every year. The page compares that harvest with the yield of the same policy in the averaged deterministic model.

**Model.** A population with pre-harvest size $Y_t$ is harvested by a constant-effort policy $h_\theta(y)=\theta y$ with fixed $\theta\in(0,1)$, leaving escapement $u_\theta(y)=(1-\theta)y$. It then reproduces in a random environment $\xi_{t+1}$ (i.i.d.):

$$Y_{t+1}=u_\theta(Y_t)\,f\big(u_\theta(Y_t),\xi_{t+1}\big),$$

where $f(x,\xi)$ is the per-capita reproduction factor at escapement $x$ in environment $\xi$. Let $\bar f(x)=\mathbb{E}f(x,\xi_1)$ and $\bar F(x)=x\bar f(x)$ for $x\ge0$. When $Y_t$ converges to a stationary law $\pi_\theta$ with stationary return $Y_\infty\sim\pi_\theta$, the long-run average and expected yields both converge to the **expected steady-state yield** $\mathbb{E}h_\theta(Y_\infty)=\theta\,\mathbb{E}Y_\infty$. In the averaged deterministic model $x_{t+1}=x_t\bar f(x_t)$, the same policy has a positive equilibrium return $\hat y_\theta>0$ when $\hat y_\theta=\bar F\big((1-\theta)\hat y_\theta\big)$. Its deterministic yield is then $\theta\hat y_\theta$.

**Theorem.** *(Constant effort.)* If $\bar F$ is strictly concave, then every constant-effort policy $h_\theta(y)=\theta y$ has expected steady-state yield strictly below its deterministic yield, $\theta\,\mathbb{E}Y_\infty<\theta\hat y_\theta$, whenever its stationary return $Y_\infty$ has finite mean and is not almost surely constant, and its deterministic model has a positive equilibrium return $\hat y_\theta$.

(The source states the randomness condition as the unharvested dynamics $X_{t+1}=X_tf(X_t,\xi_{t+1})$ not being purely deterministic. That condition does not exclude a constant stationary return, so the page uses the condition that $Y_\infty$ is not almost surely constant, which is the condition the source's proof uses.)

## Expansion

For constant effort, stationarity gives $\mathbb{E}Y_\infty=\mathbb{E}\bar F\big((1-\theta)Y_\infty\big)$. The source's proof of Theorem 3.2 prints an extra factor $\frac{1}{1-\theta}$ here, which is inconsistent with its own next step $\mathbb{E}Y_\infty\le\bar F((1-\theta)\mathbb{E}Y_\infty)$. Jensen's inequality for strictly concave $\bar F$ then gives $\mathbb{E}Y_\infty<\bar F\big((1-\theta)\mathbb{E}Y_\infty\big)$ for non-degenerate $Y_\infty$. The map $y\mapsto\bar F((1-\theta)y)-y$ is strictly concave and vanishes at $0$ and at the deterministic equilibrium $\hat y_\theta$, so it is positive only between them. So this forces $\mathbb{E}Y_\infty<\hat y_\theta$, which is the strict loss $\theta\,\mathbb{E}Y_\infty<\theta\hat y_\theta$. Environmental fluctuations are therefore generically detrimental to yield.

## Sources

- Alexandru Hening, "Coexistence, extinction, and optimal harvesting in discrete-time stochastic population models", arXiv:1911.08398 (2019), Section 3, Theorem 3.2, <https://doi.org/10.48550/arXiv.1911.08398>.
