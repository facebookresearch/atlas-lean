
# Entrepreneurs with geometric Brownian productivity

An entrepreneur with human capital $x > 0$ has flow utility $\log c_t + \beta \log \ell_t$, with $\beta > 0$. She consumes her income $c_t = \psi_t x_t$, where $\psi_t > 0$ is common to all entrepreneurs, and splits her unit of time as $e_t + \ell_t + \tau = 1$, where $\tau \in [0, 1)$ is wasted time; write $\Omega = 1 - \tau$. Her human capital follows

$$d x_t = \varphi e_t\, x_t\, dt + \sigma x_t\, dB_t,$$

with $\varphi > 0$ and $\sigma > 0$. She loses her position at rate $\delta + \bar\delta$, where $\delta \ge 0$ is creative destruction and $\bar\delta > 0$ is exogenous destruction, and then becomes a worker with value $V^w(t)$. With discount rate $\rho > 0$, her value $V(x, t)$ satisfies the Hamilton–Jacobi–Bellman equation

$$\rho V = \max_{0 \le e < \Omega} \Bigl[ \log \psi_t + \log x + \beta \log(\Omega - e) + \varphi e\, x V_x + \tfrac12 \sigma^2 x^2 V_{xx} + V_t + (\delta + \bar\delta)(V^w(t) - V) \Bigr].$$

*Distribution.* With constant effort $e^*$, write $\mu = \varphi e^*$ and $\tilde\mu = \mu - \sigma^2/2$. Creative destruction passes $x$ to the successor, while exogenous destruction replaces the entrepreneur by one with the minimum human capital $x_0 > 0$, which is also a reflecting barrier. A *stationary density* of $x$ is a density $f$ on $(x_0, \infty)$ that is twice continuously differentiable and satisfies the stationary forward equation

$$0 = -\bar\delta f(x) - \frac{d}{dx}\bigl[\mu x f(x)\bigr] + \frac12 \frac{d^2}{dx^2}\bigl[\sigma^2 x^2 f(x)\bigr] \qquad (x > x_0),$$

with total mass $1$ and with probability flux $J(x) = \mu x f(x) - \tfrac12 \frac{d}{dx}[\sigma^2 x^2 f(x)]$ equal to $\bar\delta$ at $x_0^+$, the rate at which new entrepreneurs enter at $x_0$. *Power-law inequality* is $\eta = 1/\xi$ when $\mathbb P(x > y) = (y/x_0)^{-\xi}$.

## Depends on

None: the definition is stated directly in terms of an optimization problem and a differential equation; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.A, the entrepreneur's problem (8)–(12), and Section IV.B, the destruction processes, the reflecting barrier and the forward equation (15) (p. 1800).
