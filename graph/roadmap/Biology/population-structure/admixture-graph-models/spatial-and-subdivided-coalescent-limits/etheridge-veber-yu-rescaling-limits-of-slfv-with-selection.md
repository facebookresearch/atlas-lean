# Etheridge-Veber-Yu rescaling limits of the spatial Lambda-Fleming-Viot process with selection

With fixed event radius, impact $un^{-1/3}$ and selective events $\sigma n^{-2/3}$ times as frequent as neutral ones, the locally averaged SLFV with selection converges to a stochastic Fisher-KPP equation in $d = 1$ and to its deterministic version in $d \ge 2$.

Consider the spatial $\Lambda$-Fleming-Viot process with selection on $\mathbb R^d$ for two types, with $w_t(x)$ the local proportion of the unfavoured type $0$. All events have radius $R$ and impact $u_n = un^{-1/3}$; neutral events have intensity $dx \otimes dt \otimes \delta_R(dr)$ and selective events, at which type $1$ is favoured, intensity $s_n\,dx \otimes dt \otimes \delta_R(dr)$ with $s_n = \sigma n^{-2/3}$, where $u, \sigma \gt 0$. Let $V_R$ be the volume of the ball $B(0,R)$, set $\bar w^n_t(x) = V_R^{-1}\int_{B(n^{1/3}x,R)}w_{nt}(y)\,dy$, let $\bar M^n_t$ be the measure with density $\bar w^n_t$, and let $\Gamma_R = V_R^{-1}\int_{B(0,R)}\int_{B(x,R)}z_1^2\,dz\,dx$.

**Theorem (Etheridge, Véber and Yu, 2020).** If $\bar M^n_0$ converges in distribution, then $(\bar M^n_t)_{t \ge 0}$ converges weakly in $D_{M_\lambda}[0,\infty)$ to a continuous Markov process whose density solves, in the weak martingale-problem sense,

$$
\partial_tw = \frac{u\Gamma_R}{2}\Delta w - u\sigma V_R\,w(1-w) + \mathbf 1_{\{d = 1\}}\,2Ru\sqrt{w(1-w)}\,\dot W,
$$

where $\dot W$ is space-time white noise: in $d = 1$ (where $V_R = 2R$) the limit is the stochastic Fisher-KPP equation, with martingale quadratic variation $4R^2u^2\int_0^t\langle w_s(1-w_s), f^2\rangle ds$, and in $d \ge 2$ the noise vanishes and the limit is the deterministic Fisher-KPP equation. The exponents solve $1 - \gamma = 2\beta$, $1 - \delta - \gamma = 0$, $\beta = \gamma$ for space scale $n^\beta$, impact $n^{-\gamma}$ and selection $n^{-\delta}$; for stable radii $\mu(dr) = r^{-d-\alpha-1}\mathbf 1_{\{r \ge 1\}}dr$ with $1 \lt \alpha \lt 2$ and $\beta = 1/(2\alpha-1)$, $\gamma = (\alpha-1)/(2\alpha-1)$, $\delta = \alpha/(2\alpha-1)$, the source proves the analogous limits with a fractional Laplacian.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](../../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/stochastic-heat-equation-walsh-mild-solution.md)

## Proof depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [Space-time white noise](../../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The spatial $\Lambda$-Fleming-Viot process with selection, its state space of measures with Lebesgue spatial marginal, and its branching-coalescing dual.
2. Generator calculations for test functions $\langle\bar w^n, f\rangle$ showing the diffusive, selective and noise terms and why the local averaging is not Markovian.
3. Tightness, identification of the limiting martingale problem in $d = 1$ and $d \ge 2$, and uniqueness through the dual; the stable-radii case.

## Sources

- [Etheridge, Véber and Yu, *Rescaling limits of the spatial Lambda-Fleming-Viot process with selection*, Electronic Journal of Probability (2020)](https://doi.org/10.1214/20-EJP523)
