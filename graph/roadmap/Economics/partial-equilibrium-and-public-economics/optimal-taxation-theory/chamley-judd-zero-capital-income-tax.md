# Chamley–Judd zero long-run capital income tax theorem

Work in the [continuous-time Ramsey growth economy](continuous-time-ramsey-growth-economy.md), with $U$, $u_K$, $u_W$ and $F$ satisfying the smoothness and concavity conditions stated there, capital income tax rates bounded above by the finite constant $\bar\tau$ of that page, and government spending $G(s)$ converging to a constant as $s \to \infty$.

1. **Representative household (Chamley).** Let a Ramsey plan with capital income tax path $\tau_k$ be given, and suppose that there is $s_0 \ge 0$ with $\tau_k(s) < \bar\tau$ for every $s \ge s_0$, that the plan has multipliers $(\Phi, \mu)$ on $[s_0, \infty)$ in the sense of that page, and that the allocation $(c(s), l(s), k(s))$ and the costate $\mu(s)$ converge as $s \to \infty$ to finite limits, with $\dot c, \dot l, \dot k \to 0$, a nonzero limiting costate and an interior limiting allocation, $c, l, k > 0$. Then

    $$
    \lim_{s \to \infty} \tau_k(s) = 0.
    $$

2. **Capitalists and workers (Judd).** In Judd's variant, with any welfare weights $\gamma_K, \gamma_W \ge 0$, not both zero, including $\gamma_K = 0$, in which only workers' utility carries weight, let a Ramsey plan be given. Suppose that there is $s_0 \ge 0$ with $\tau_k(s) < \bar\tau$ for every $s \ge s_0$, that the plan has multipliers $(\Phi, \psi, \mu)$ on $[s_0, \infty)$ in the sense of that page, and that the allocation $(c_K(s), c_W(s), l(s), k(s))$ and the costate $\mu(s)$ converge to finite limits, with vanishing time derivatives of the allocation, a nonzero limiting costate and an interior limiting allocation. Then the limiting tax rate on capital income is again zero.

The hypotheses that the plan and its multipliers converge, and that the tax bound is eventually slack, are part of the theorem: Straub and Werning (2020) show that optimal plans need not satisfy them, and that the limiting capital income tax can then remain positive. Provided the plan and its multipliers converge in this sense, a permanent capital income tax would compound into an ever larger distortion of the intertemporal choice, so in the long run revenue should come from other sources, as Judd (1985) and Chamley (1986) found.

## Depends on

- [Continuous-time Ramsey growth economy](continuous-time-ramsey-growth-economy.md)

## Informally uses

- [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md)

## Expansion

1. **Primal formulation and multipliers.** The model page shows that a competitive equilibrium allocation satisfies the resource constraint, the implementability condition and the tax bound. Deriving the multiplier conditions on a tail where the bound is slack requires an infinite-horizon maximum principle with an integral implementability constraint (whose right-hand side also depends on the initial control), which the linked [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md) does not state. Because this theorem assumes the existence of multipliers $(\Phi, \mu)$ (and $\psi$ in Judd's variant) directly as a hypothesis, the proof below uses only the costate equation and does not invoke the maximum principle.
2. **Planner's steady state.** Along the tail $\dot \mu = (\rho - F_k(k, l)) \mu$. If $\mu$ converges to $\bar \mu \ne 0$ and $(k, l)$ to an interior limit $(\bar k, \bar l)$, then $\dot \mu$ converges to $(\rho - F_k(\bar k, \bar l)) \bar \mu$, and this limit must be zero for $\mu$ to converge, so $F_k(\bar k, \bar l) = \rho$.
3. **Household's steady state.** The household's Euler equation reads $\bar r = \rho - \frac{d}{ds} \log U_c(c, l)$. With $(c, l)$ converging to an interior limit and $\dot c, \dot l \to 0$, the right side tends to $\rho$, so $(1 - \tau_k) F_k(k, l) \to \rho$. Together with $F_k(k, l) \to \rho > 0$ this gives $\tau_k \to 0$. In Judd's variant the capitalists' Euler equation $\bar r = \rho - \frac{d}{ds} \log u_K'(c_K)$ gives the same conclusion.

## Sources

- Christophe Chamley, "Optimal Taxation of Capital Income in General Equilibrium with Infinite Lives", *Econometrica* 54(3):607–622, 1986, [doi:10.2307/1911310](https://doi.org/10.2307/1911310); Theorem 1.
- Kenneth L. Judd, "Redistributive taxation in a simple perfect foresight model", *Journal of Public Economics* 28(1):59–83, 1985, [doi:10.1016/0047-2727(85)90020-9](https://doi.org/10.1016/0047-2727(85)90020-9).
- Ludwig Straub and Iván Werning, "Positive Long-Run Capital Taxation: Chamley–Judd Revisited", *The American Economic Review* 110(1):86–119, 2020, [doi:10.1257/aer.20150210](https://doi.org/10.1257/aer.20150210); Propositions 2 and 3 for the two-class model, and Propositions 6 and 7 for the representative-agent model with bounded capital taxes.
