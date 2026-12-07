# Bazykin–Berezovskaya entry–exit relation

This page concerns orbits of the fast–slow Bazykin–Berezovskaya predator–prey model that land on the prey axis where it is attracting and then drift slowly into its repelling part. It asks at which prey level such an orbit leaves the prey axis.

**Model.** Prey (resource) $u\in[0,1]$ and predator (production) $v\ge0$ evolve by

$$\dot u=-uv+\varepsilon\,u(u-l)(1-u),\qquad \dot v=-\gamma v(m-u),$$

with Allee threshold $0<l<1$, predator break-even prey level $m>0$, conversion ratio $\gamma>0$ and $0<\varepsilon\ll1$: predation is fast, prey growth slow. The overdot is the derivative with respect to the fast time $t$. The critical manifold is the prey axis $\mathcal C_0=\{v=0\}$. On it, the fast eigenvalue (the eigenvalue in the $v$ direction of the fast subsystem $\dot u=-uv$, $\dot v=-\gamma v(m-u)$) is $-\gamma(m-u)$, so $\mathcal C_0$ is attracting where $u<m$ and repelling where $u>m$.

**Slow flow.** In the slow time $\tau=\varepsilon t$, the prey level on $\mathcal C_0$ evolves by $u'=u(u-l)(1-u)$, where $'$ is the derivative with respect to $\tau$. An orbit lands on $\mathcal C_0$ at the entry prey level $u_\infty$. Then $u(\tau)$ is the solution of the slow flow with $u(0)=u_\infty$, and $\tau_E$ is the slow exit time, at which $u(\tau_E)=u_E$. The integral $\int_0^{\tau_E}\cdots\,d\tau$ is taken over the slow time $\tau$ from the entry time $0$ to the exit time $\tau_E$, so $\int_0^{\tau_E}-\gamma(m-u(\tau))\,d\tau$ is the fast eigenvalue accumulated along the slow flow between entry and exit. Here $\log$ is the natural logarithm.

**Theorem.** For $l<m<1$, an orbit that lands on $\mathcal C_0$ at $u_\infty\in(l,m)$ drifts slowly toward $u=1$, crosses into the repelling part, and leaves $\mathcal C_0$ at the exit point $u_E\in(m,1)$ determined to leading order by

$$l(1-m)\log\frac{1-u_E}{1-u_\infty}+m(l-1)\log\frac{u_E}{u_\infty}+(m-l)\log\frac{u_E-l}{u_\infty-l}=0,$$

the vanishing of the accumulated fast eigenvalue $\int_0^{\tau_E}-\gamma(m-u(\tau))\,d\tau$ along the slow flow. As $u_\infty\to l^+$, $u_E\to1^-$.

## Expansion

When the fast predation phase leaves the prey above the Allee threshold, the prey recovers slowly toward its carrying capacity, and the entry–exit map $u_\infty\mapsto u_E$ combined with the fast map back to $\mathcal C_0$ yields a return map whose fixed points correspond to relaxation oscillations. Fenichel theory covers the normally hyperbolic parts of $\mathcal C_0$ away from $u=m$, and the entry–exit function handles the passage through that non-hyperbolic point.

## Sources

- J. Borsotti, M. Sensi, "A geometric analysis of the Bazykin-Berezovskaya predator-prey model with Allee effect in an economic framework", *Nonlinear Analysis: Real World Applications* 89 (2026), 104534, Section 3.3, entry–exit relation, Eqs. (19)–(21), <https://doi.org/10.1016/j.nonrwa.2025.104534> (preprint arXiv:2504.10355).
