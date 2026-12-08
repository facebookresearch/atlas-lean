# Threshold optimality in cooperative harvesting

When the owners of renewable resource stands cooperate, they choose one common harvesting strategy, so the market rate that sets the price is the rate of their own strategy. This page asks what value this mean field control problem has and which strategy attains it.

A renewable resource stand (in the Faustmann model, the wood volume of a forest) follows a regular one-dimensional Itô diffusion $dX_t = \mu(X_t)\,dt + \sigma(X_t)\,dW_t$ on $(0,\infty)$, where $W$ is a standard Brownian motion and $\mu$, $\sigma > 0$ are continuous. $\mathbb{P}_x$ and $\mathbb{E}_x$ denote probability and expectation for the stand started at $x$. An owner harvests at stopping times $\tau_1 < \tau_2 < \dots$ with $\tau_n \to \infty$, each harvest resetting the stand to a fixed level $y_0 > 0$ at fixed cost $K > 0$. A strategy $R = (\tau_n)$ is *admissible* when the stand just before each harvest, $X_{\tau_n-}$, is at least $y_0$. It is *stationary* when $\tau_{n+1} = \tau \circ \theta_{\tau_n} + \tau_n$ for one stopping time $\tau$ with $X_\tau \ge y_0$ and finite mean under $\mathbb{P}_{y_0}$, where $\theta$ is the shift operator. A *threshold strategy* $R(y)$, $y > y_0$, harvests whenever $X$ reaches $y$. Write $\tau_y$ for the first time $X$ reaches $y$ and $\xi(y) = \mathbb{E}_{y_0}[\tau_y]$ for the expected rotation length. A continuum of identical owners sells into one market, and the revenue $\gamma(x, q)$ of a harvest of size $x$ depends on the aggregate harvesting rate $q = (\mathbb{E}[X_{\tau-}] - y_0)/\mathbb{E}[\tau]$ given by renewal theory. Here $\tau$ generates the stationary strategy $Q$ that the owners use, and for $Q = R(y)$ this rate is $(y - y_0)/\xi(y)$. An owner who uses $R = (\tau_n)$ while the market uses $Q$ gets the long-term average reward

$$
J_x(R, Q) = \liminf_{T\to\infty} \frac1T\, \mathbb{E}_x\Big[\sum_{n : \tau_n \le T} \big(\gamma(X_{\tau_n-}, q) - K\big)\Big] .
$$

The *mean field control problem* maximizes $J_x(R, R)$ over all admissible stationary strategies $R$. Its *value* is the supremum of $J_x(R, R)$ over these strategies.

**Standing assumptions** (Assumptions 2.1 and 2.7 of the source). (1) $X$ is positively recurrent with an integrable stationary distribution, and $0$ is an entrance boundary. (2) There is $y_1\ge y_0$ such that the drift $\mu$ is increasing on $(0,y_1]$ and strictly decreasing on $(y_1,\infty)$. (3) The scale density $s(x)=\exp\big(-\int_a^x 2\mu(y)/\sigma^2(y)\,dy\big)$ (for a fixed $a>0$) satisfies $s(x)\to\infty$ as $x\to\infty$ (the source's comment on this item calls $s$ the speed density, but it is defined as the scale density). (4) The revenue is $\gamma(y,z)=(y-y_0)\varphi(z)$ for a continuously differentiable, strictly decreasing $\varphi:\big[0,(\hat y_0-y_0)/\xi(\hat y_0)\big]\to\mathbb R_+$, where $\hat y_0$ is the unique maximizer of $y\mapsto(y-y_0)/\xi(y)$ on $(y_0,\infty)$ (Lemma 2.5). So $(\hat y_0-y_0)/\xi(\hat y_0)$ is the largest harvesting rate a threshold strategy produces.

**Theorem.** Under these assumptions, the mean field control problem, in which all owners use a common strategy and the market rate is that strategy's own harvesting rate, has value $\sup_y H(y)$ with

$$
H(y) = \frac{\gamma\big(y, \frac{y - y_0}{\xi(y)}\big) - K}{\xi(y)},
$$

and the threshold strategy $R(y^p)$ at a maximizer $y^p$ of $H$ is optimal among stationary strategies.

## Expansion

For a fixed market rate the single-owner problem is a classical long-run average impulse control problem, solved by maximizing $(\gamma(y,q) - K)/\xi(y)$ over thresholds $y>y_0$.

## Sources

- Sören Christensen, Berenice Anne Neumann and Tobias Sohr, *Competition versus Cooperation: A class of solvable mean field impulse control problems*, arXiv:2010.06452, Theorem 5.1 (Section 5). <https://doi.org/10.48550/arXiv.2010.06452> Published version: SIAM Journal on Control and Optimization 59 (2021) 3946–3972, <https://doi.org/10.1137/20m1373372>.
