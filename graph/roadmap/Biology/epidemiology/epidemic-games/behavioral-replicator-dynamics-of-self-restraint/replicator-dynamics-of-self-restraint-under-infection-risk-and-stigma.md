# Replicator dynamics of self-restraint under infection risk and stigma

**Model.** A constant population chooses between going out ($G$) and staying home ($S$); $x$ is the share going out. Fix real parameters $u_{\mathrm{out}}, u_{\mathrm{home}}, \eta, c, \sigma, \zeta_0, \zeta_1, \rho$ (each statement below says which signs it uses) and $\iota \in \{0, 1\}$, which marks a non-binding state of emergency that multiplies stigma by $1 + \rho$. Payoffs are

$$\pi_G(x) = u_{\mathrm{out}} - \eta x\, c - (1 + \rho\iota)\,\sigma\,(\zeta_0 - \zeta_1 x), \qquad \pi_S = u_{\mathrm{home}},$$

with $\gamma(x) = \eta x$ the subjective probability of infection, $c$ the infection cost, $\sigma$ the relative stigma weight and $s(x) = \zeta_0 - \zeta_1 x$ the stigma cost. Write $\Delta = u_{\mathrm{out}} - u_{\mathrm{home}}$, $\sigma_\iota = (1 + \rho\iota)\sigma$ and, when $\eta c \ne \sigma_\iota \zeta_1$,

$$\hat{x}_\iota = \frac{\Delta - \sigma_\iota \zeta_0}{\eta c - \sigma_\iota \zeta_1}.$$

As $\pi_G$ is affine in $x$, this is the symmetric two-strategy game in which going out earns $\pi_G(1)$ against going out and $\pi_G(0)$ against staying home, and staying home earns $u_{\mathrm{home}}$ against both. The share evolves by $\dot x = F(x)$, where $F(x)$ is the going-out coordinate of the [replicator field](../../../population-dynamics/stability-of-boundary-evolutionarily-stable-stra/replicator-field.md) of this game at the state $(x, 1 - x)$; a forward solution solves it at every time $t \ge 0$. Stability is relative to the shares in $[0, 1]$: a rest point $a$ is asymptotically stable when it is [Lyapunov stable](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable.md) for the [forward solutions](is-solution.md) starting in $[0, 1]$ and, for some $\delta > 0$, attracts every forward solution starting in $[0, 1] \cap (a - \delta, a + \delta)$; it is unstable when it is not Lyapunov stable for those solutions.

**Proposition.**

1. *Replicator equation.* For every real $x$,

    $$F(x) = x(1 - x)(\pi_G(x) - \pi_S) = x(1 - x)\bigl(\Delta - \eta c\, x - \sigma_\iota(\zeta_0 - \zeta_1 x)\bigr).$$

2. *Solutions.* Every $x_0 \in [0, 1]$ is the initial value of a forward solution, and every forward solution starting in $[0, 1]$ stays in $[0, 1]$.
3. *[Rest points](rest-point.md).* If $\eta c \ne \sigma_\iota \zeta_1$, the zeros of $F$ are exactly $0$, $1$ and $\hat{x}_\iota$. If $\eta c = \sigma_\iota \zeta_1$, they are $0$ and $1$, and every real $x$ if moreover $\Delta = \sigma_\iota \zeta_0$.
4. If $\eta c > \sigma_\iota \zeta_1$, then $\hat{x}_\iota \in (0, 1)$ if and only if $\sigma_\iota \zeta_0 < \Delta < \eta c + \sigma_\iota(\zeta_0 - \zeta_1)$, and then $\hat{x}_\iota$ is asymptotically stable while $0$ and $1$ are unstable.
5. If $\eta c < \sigma_\iota \zeta_1$, then $\hat{x}_\iota \in (0, 1)$ if and only if $\eta c + \sigma_\iota(\zeta_0 - \zeta_1) < \Delta < \sigma_\iota \zeta_0$, and then $\hat{x}_\iota$ is unstable while $0$ and $1$ are asymptotically stable.
6. *Effect of a non-binding emergency declaration.* If $\sigma, \rho, \zeta_1 > 0$ and, for both $\iota = 0$ and $\iota = 1$, $\eta c > \sigma_\iota \zeta_1$ and $\hat{x}_\iota \in (0, 1)$, then $\hat{x}_1 < \hat{x}_0$ (stigma amplification alone reduces going out) if and only if

    $$\Delta < \frac{\zeta_0}{\zeta_1}\, \eta c .$$

7. *Comparative statics.* If $\eta, c, \sigma, \rho, \zeta_1 > 0$, $\eta c > \sigma_\iota \zeta_1$ and $\hat{x}_\iota \in (0, 1)$, then $\hat{x}_\iota$, as a function of one parameter with the others fixed, is differentiable at the given value of that parameter, with positive derivative in $u_{\mathrm{out}}$ and $\zeta_1$ and negative derivative in $u_{\mathrm{home}}$, $\eta$, $c$ and $\zeta_0$. Its derivative in $\sigma$, and for $\iota = 1$ in $\rho$, has the sign of $\zeta_1 \Delta - \zeta_0 \eta c$: it is negative when $\Delta < \zeta_0 \eta c / \zeta_1$ and positive when $\Delta > \zeta_0 \eta c / \zeta_1$.
8. *Under $\zeta_0 > \zeta_1 > 0$ (so $s(1) > 0$).* Then $\Delta < (\zeta_0/\zeta_1)\,\eta c$ whenever $\eta c > \sigma_\iota \zeta_1$ and $\hat{x}_\iota \in (0, 1)$. If moreover $\sigma, \rho > 0$, the declaration lowers the share, $\hat{x}_1 < \hat{x}_0$, whenever $\eta c > \sigma_\iota \zeta_1$ and $\hat{x}_\iota \in (0, 1)$ for both $\iota = 0$ and $\iota = 1$; and whenever $\eta c > \sigma_\iota \zeta_1$ and $\hat{x}_\iota \in (0, 1)$, the derivative of $\hat{x}_\iota$ in $\sigma$, and for $\iota = 1$ in $\rho$, is negative.

## Sources

- K. Kurita, S. Managi, "COVID-19 and stigma: evolution of self-restraint behavior", Dynamic Games
  and Applications 12 (2022), Eqs. 1-14, Lemmas 1-2 and Propositions 1-4,
  <https://doi.org/10.1007/s13235-022-00426-2> (PMC8788405).
