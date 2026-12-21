# Hyperbolic leader–follower swarm model with nonlocal turning

Let $u^\pm(x, t)$ and $v^\pm(x, t)$ be the [densities](densities.md) of followers and leaders moving right ($+$) or left ($-$) on a ring of length $L$, written as functions of $x \in \mathbb{R}$ that are $L$-periodic in $x$, over a time interval $[0, T]$. Followers move at speed $\gamma$, leaders at speeds $\beta_\pm$, and individuals reverse direction at rates $\lambda^{u^\pm}, \lambda^{v^\pm}$. The densities solve the leader–follower model with nonlocal turning if the following hold.

**Regularity.** Each of $u^\pm, v^\pm$ is a [classical density](is-classical-density.md): nonnegative and $L$-periodic in $x$ at every $t \in [0, T]$, jointly continuous on $\mathbb{R} \times [0, T]$, and differentiable in $x$ at every $t \in (0, T)$; its time derivative, taken as $0$ where it does not exist, is jointly continuous on $\mathbb{R} \times (0, T)$.

**Transport** (Eq. 1). At every $x \in \mathbb{R}$ and $t \in (0, T)$ the time derivatives exist and

$$\partial_t u^\pm \pm \gamma\, \partial_x u^\pm = \mp \lambda^{u^+} u^+ \pm \lambda^{u^-} u^-, \qquad \partial_t v^\pm \pm \beta_\pm\, \partial_x v^\pm = \mp \lambda^{v^+} v^+ \pm \lambda^{v^-} v^-.$$

**Turning rates** (Eqs. 2–4). For $i \in \{u, v\}$,

$$\lambda^{i^\pm} = \lambda_1 + \lambda_2\, f(y^{i^\pm}), \qquad f(y) = \tfrac12 + \tfrac12 \tanh(y - y_0), \qquad y^{i^\pm} = Q_r^{i^\pm} + Q_a^{i^\pm} + Q_l^{i^\pm}.$$

**Nonlocal signals** (Eqs. 5–6 and 9–10). With the total density $N = u^+ + u^- + v^+ + v^-$ and kernels $K_r, K_a, K_l$ on $(0, \infty)$, repulsion and attraction act identically on both groups,

$$Q_r^{i^\pm} = q_r \int_0^\infty K_r(s)\big[N(x \pm s) - N(x \mp s)\big]\, ds, \qquad Q_a^{i^\pm} = -q_a \int_0^\infty K_a(s)\big[N(x \pm s) - N(x \mp s)\big]\, ds,$$

while leaders receive a constant alignment bias and followers react to oncoming individuals,

$$Q_l^{v^\pm} = \mp 2q_l\,\varepsilon\int_0^\infty K_l(s)\,ds, \qquad Q_l^{u^\pm} = q_l\int_0^\infty K_l(s)\big[u^\mp(x \pm s) + \alpha^\mp v^\mp(x \pm s) - u^\pm(x \mp s) - \alpha^\pm v^\pm(x \mp s)\big]\, ds .$$

At every $x$ and every $t \in [0, T]$ the integrands of $Q_r$, $Q_a$ and $Q_l^{u^\pm}$ are integrable on $(0, \infty)$. The integral $\int_0^\infty K_l(s)\,ds$ in $Q_l^{v^\pm}$ is taken as $0$ when $K_l$ is not integrable on $(0, \infty)$. The orientation bias $\varepsilon$ enters leader alignment, the speeds $\beta_\pm$ enter leader transport, and the conspicuousness weights $\alpha^\pm$ enter follower alignment. The parameters and kernels are otherwise arbitrary: no sign conditions, no initial condition and no conservation law are part of the model, and the kernels need not be the source's translated Gaussians (Eq. 8).

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- [Admissible](admissible.md): the sign conditions of the source, nonnegative speeds, turning parameters, interaction strengths, orientation bias and conspicuousness weights, and nonnegative kernels integrable on $(0, \infty)$.
- [Mass conservation in the hyperbolic leader–follower swarm model](leader-follower-model-conservation.md): for such parameters on a ring of length $L > 0$ over $[0, T]$ with $T > 0$, the follower mass and the leader mass are separately constant, the turning rate is monotone in the signal, and for $\alpha^+ = \alpha^- = 1$ follower alignment weights followers and leaders equally.

## Sources

- S. Bernardi, R. Eftimie, K. J. Painter, *Leadership through influence: what mechanisms allow leaders to steer a swarm?*, Bull. Math. Biol. (2021), Sect. 2, Eqs. (1)–(6) and (9)–(10), and Table 1. <https://doi.org/10.1007/s11538-021-00901-8> (PMCID: PMC8110512)
