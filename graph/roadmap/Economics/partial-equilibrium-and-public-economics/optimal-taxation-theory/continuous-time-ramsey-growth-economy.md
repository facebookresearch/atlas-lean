# Continuous-time Ramsey growth economy

The continuous-time Ramsey growth economy is a one-good economy with capital, in continuous time $s \ge 0$, in which a government finances an exogenous spending path with proportional taxes on capital and labor income and with debt, announcing and committing to the whole tax path at time $0$.

### Primitives

- A discount rate $\rho > 0$.
- A production function $F(k, l)$ of capital $k \ge 0$ and labor $l \ge 0$ that is twice continuously differentiable and concave, has constant returns to scale and positive marginal products $F_k, F_l > 0$. Factor prices are $r = F_k(k, l)$ and $w = F_l(k, l)$, so $F(k, l) = r k + w l$.
- A continuous path $G : [0, \infty) \to [0, \infty)$ of government spending.
- Initial capital $k_0 > 0$, initial government debt $b_0 \in \mathbb{R}$, and a finite bound $\bar\tau \in (0, \infty)$ on capital income tax rates; Chamley (1986) takes $\bar\tau = 1$.
- A *tax path* is a pair of bounded measurable functions $\tau_k, \tau_l : [0, \infty) \to \mathbb{R}$ with $\tau_k(s) \le \bar\tau$ for every $s$. After-tax factor prices are $\bar r = (1 - \tau_k) r$ and $\bar w = (1 - \tau_l) w$.

### Representative-household economy

A representative household with utility $U(c, l)$ of consumption $c > 0$ and labor $l$, twice continuously differentiable, strictly increasing in $c$, strictly decreasing in $l$ and strictly concave, owns the capital $k$ and the government debt $b$, with wealth $a = k + b$. Given a tax path and the induced price paths, it chooses $c, l, a$ to maximize $\int_0^\infty e^{-\rho s} U(c(s), l(s)) \, ds$ subject to

$$
\dot a = \bar r \, a + \bar w \, l - c, \qquad a(0) = k_0 + b_0, \qquad \lim_{s \to \infty} e^{-\int_0^s \bar r(\sigma) \, d\sigma} a(s) \ge 0 .
$$

Debt evolves by the government budget constraint

$$
\dot b = \bar r \, b + G - \tau_k \, r \, k - \tau_l \, w \, l, \qquad b(0) = b_0 .
$$

A *competitive equilibrium* is a tax path together with paths $(c, l, k, b)$ with $c > 0$ and $k \ge 0$, prices $r = F_k(k, l)$ and $w = F_l(k, l)$, such that $(c, l, a)$ with $a = k + b$ solves the household's problem and the government budget constraint holds. Subtracting the two budget constraints and using $F = r k + w l$ gives the resource constraint

$$
\dot k = F(k, l) - c - G, \qquad k(0) = k_0 .
$$

At an interior choice the household's conditions are $U_l + \bar w \, U_c = 0$, the Euler equation $\frac{d}{ds} U_c = (\rho - \bar r) \, U_c$ and the transversality condition $\lim_{s \to \infty} e^{-\rho s} U_c(c(s), l(s)) \, a(s) = 0$. Differentiating $e^{-\rho s} U_c \, a$ along these conditions and integrating shows that every interior competitive equilibrium allocation satisfies the *implementability condition*

$$
\int_0^\infty e^{-\rho s} \big( U_c(c, l) \, c + U_l(c, l) \, l \big) \, ds = U_c\big(c(0), l(0)\big) \, (k_0 + b_0),
$$

and the *tax bound* $(1 - \bar\tau) F_k(k, l) \le \rho - \frac{d}{ds} \log U_c(c, l)$. A *Ramsey plan* is a competitive equilibrium that maximizes $\int_0^\infty e^{-\rho s} U(c, l) \, ds$ among all competitive equilibria. In *primal form*, the government's problem is to choose $(c, l, k)$ satisfying the resource constraint, the implementability condition and the tax bound.

*Multipliers.* Let $(c, l, k)$ be the allocation of a Ramsey plan and let $s_0 \ge 0$ be such that $\tau_k(s) < \bar\tau$ for every $s \ge s_0$. *Multipliers* of the plan on $[s_0, \infty)$ are a constant $\Phi$, the multiplier on the implementability condition, and a locally absolutely continuous function $\mu : [s_0, \infty) \to \mathbb{R}$, the costate of capital, such that for almost every $s \ge s_0$ the current-value Hamiltonian

$$
H = U(c, l) + \Phi \big( U_c(c, l) \, c + U_l(c, l) \, l \big) + \mu \big( F(k, l) - c - G \big)
$$

satisfies $H_c = H_l = 0$ at $(c(s), l(s), k(s), \mu(s))$, and

$$
\dot \mu = \big( \rho - F_k(k, l) \big) \, \mu .
$$

### Judd's two-class variant

In Judd's variant the representative household is replaced by two classes. *Capitalists* own the capital and the debt, with wealth $a_K = k + b$, do not work, and have utility $\int_0^\infty e^{-\rho s} u_K(c_K) \, ds$ with $u_K$ twice continuously differentiable, strictly increasing and strictly concave on $(0, \infty)$; they choose $c_K > 0$ and $a_K$ subject to $\dot a_K = \bar r \, a_K - c_K$, $a_K(0) = k_0 + b_0$ and the no-Ponzi condition above. *Workers* do not save and consume their after-tax wage income, $c_W = \bar w \, l$, choosing labor $l$ to maximize a utility $u_W(c_W, l)$ that is twice continuously differentiable, strictly increasing in $c_W$, strictly decreasing in $l$ and strictly concave. Given *welfare weights* $\gamma_K, \gamma_W \ge 0$, not both zero, the government maximizes

$$
\int_0^\infty e^{-\rho s} \big( \gamma_K \, u_K(c_K) + \gamma_W \, u_W(c_W, l) \big) \, ds
$$

over competitive equilibria, defined as above with the resource constraint $\dot k = F(k, l) - c_K - c_W - G$. At an interior equilibrium the capitalists satisfy $\frac{d}{ds} u_K'(c_K) = (\rho - \bar r) \, u_K'(c_K)$ and $\lim_{s \to \infty} e^{-\rho s} u_K'(c_K(s)) \, a_K(s) = 0$, and the workers satisfy $\bar w \, \partial_c u_W + \partial_l u_W = 0$. The same integration gives the capitalists' implementability condition $\int_0^\infty e^{-\rho s} u_K'(c_K) \, c_K \, ds = u_K'(c_K(0)) \, (k_0 + b_0)$, and, at dates with $l > 0$, the workers' condition becomes $c_W \, \partial_c u_W(c_W, l) + l \, \partial_l u_W(c_W, l) = 0$. *Multipliers* of a plan on a tail $[s_0, \infty)$ on which $\tau_k < \bar\tau$ are a constant $\Phi$, a measurable function $\psi$ and a locally absolutely continuous costate $\mu$ such that the current-value Hamiltonian

$$
H = \gamma_K u_K(c_K) + \gamma_W u_W(c_W, l) + \Phi \, u_K'(c_K) \, c_K + \psi \big( c_W \, \partial_c u_W + l \, \partial_l u_W \big) + \mu \big( F(k, l) - c_K - c_W - G \big)
$$

has $H_{c_K} = H_{c_W} = H_l = 0$ almost everywhere on the tail and $\dot \mu = (\rho - F_k(k, l)) \, \mu$.

## Sources

- Christophe Chamley, "Optimal Taxation of Capital Income in General Equilibrium with Infinite Lives", *Econometrica* 54(3):607–622, 1986, [doi:10.2307/1911310](https://doi.org/10.2307/1911310).
- Kenneth L. Judd, "Redistributive taxation in a simple perfect foresight model", *Journal of Public Economics* 28(1):59–83, 1985, [doi:10.1016/0047-2727(85)90020-9](https://doi.org/10.1016/0047-2727(85)90020-9).
- Ludwig Straub and Iván Werning, "Positive Long-Run Capital Taxation: Chamley–Judd Revisited", *The American Economic Review* 110(1):86–119, 2020, [doi:10.1257/aer.20150210](https://doi.org/10.1257/aer.20150210); Section I for the two-class model and Section II for the representative-agent model with bounded capital taxes.
