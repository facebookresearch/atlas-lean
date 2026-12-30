# Herd immunity under an integrable control

Let $\beta$, $\gamma$ and $u_{\max}$ be real numbers with $\gamma>0$ and $u_{\max}<\beta$: the transmission rate, the recovery rate and the bound on the control. Let $u:\mathbb R\to\mathbb R$ be an [admissible control](is-admissible.md) with bound $u_{\max}$, that is, a Borel measurable function with $0\le u(t)\le u_{\max}$ for every $t$; in particular $u_{\max}\ge0$ and $\beta>0$. Suppose moreover that $u$ is integrable on $(0,\infty)$. Let $(s,i)$, the susceptible and infectious densities, be a [trajectory of the controlled SIR system](is-solution.md)

$$
\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma\,i
$$

in the Carathéodory sense: $s$ and $i$ are continuous on $[0,\infty)$ and satisfy the integrated equations on $[0,t]$ for every $t\ge0$. Suppose that it starts in the [invariant triangle](triangle.md), that is, $s(0)>0$, $i(0)>0$ and $s(0)+i(0)\le1$, and that $s(t)\to s_\infty$ as $t\to\infty$. Then

$$
s_\infty<\frac{\gamma}{\beta},
$$

so the susceptible fraction ends below the [herd-immunity threshold](threshold.md) $\gamma/\beta$.

Under these hypotheses the limit $s_\infty$ always exists: see [Asymptotic behaviour of controlled SIR trajectories](asymptotic-behaviour-of-controlled-sir-trajectories.md).

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Theorem 2.6 (asymptotics for an integrable control). <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis 31 (2024).
