# Fast collapse threshold and entry–exit map in the Bazykin–Berezovskaya model

**Model.** Prey (resource) $u\in[0,1]$ and predator (production) $v\ge0$ evolve by

$$\dot u=-uv+\varepsilon\,u(u-l)(1-u),\qquad \dot v=-\gamma v(m-u),$$

with Allee threshold $0<l<1$, predator break-even prey level $m>0$, conversion ratio $\gamma>0$ and $0<\varepsilon\ll1$: predation is fast, prey growth slow. The critical manifold is the prey axis $\mathcal C_0=\{v=0\}$, attracting where $u<m$ and repelling where $u>m$.

**Fast subsystem ($\varepsilon=0$).** $\dot u=-uv$, $\dot v=-\gamma v(m-u)$, the susceptible–infected part of an SIR model with $m^{-1}$ playing the role of $R_0$.
- (Proposition 1) Every trajectory converges to $\mathcal C_0$.
- (Proposition 2) $\Gamma(u,v)=m\log u-u-v/\gamma$ is a constant of motion on $\{u>0\}$, and for initial data with $u_0>0$ and $v_0>0$ the limit prey level satisfies $u_\infty\in(0,\min\{m,u_0\})$. The positivity hypotheses are needed: every point of the prey axis $\{v=0\}$ is an equilibrium of the fast subsystem, so a start $(u_0,0)$ with $u_0\ge m$ has $u_\infty=u_0\notin(0,m)$, and $u_0=0$ gives $u_\infty=0$.
- (Proposition 3) Assume $m>l$ and start $\mathcal O(1)$ away from $\mathcal C_0$. Then the fast predation phase drives the prey below the Allee threshold, $u_\infty\le l$, if and only if $v_0\ge\alpha(u_0)$, where $\alpha(u)=\gamma\big(m\log(u/l)-u+l\big)$ is the level curve of $\Gamma$ through $(l,0)$. If $m<(l-1)/\log l$, $\alpha$ is positive exactly on $(l,\tilde u)$ with $\tilde u\in(m,1)$ its unique zero there; if $m>(l-1)/\log l$, $\alpha>0$ exactly for $u_0>l$.

**Entry–exit relation.** For $l<m<1$, an orbit that lands on $\mathcal C_0$ at $u_\infty\in(l,m)$ drifts slowly toward $u=1$, crosses into the repelling part, and leaves $\mathcal C_0$ at the exit point $u_E\in(m,1)$ determined to leading order by

$$l(1-m)\log\frac{1-u_E}{1-u_\infty}+m(l-1)\log\frac{u_E}{u_\infty}+(m-l)\log\frac{u_E-l}{u_\infty-l}=0,$$

the vanishing of the accumulated fast eigenvalue $\int_0^{\tau_E}-\gamma(m-u(\tau))\,d\tau$ along the slow flow. As $u_\infty\to l^+$, $u_E\to1^-$.

## Expansion

Since $\dot u\le0$ and $\dot u+\dot v/\gamma\le0$, both coordinates have limits, and integrability forces $v_\infty=0$; differentiating $\Gamma$ along the flow gives $m\dot u/u-\dot u-\dot v/\gamma=-mv+uv+v(m-u)=0$. Setting $\Gamma(u_0,v_0)=\Gamma(u_\infty,0)$ gives $m\log(u_\infty/u_0)=u_\infty-u_0-v_0/\gamma$, so $u_\infty$ is the zero in $(0,u_0)$ of $h(x)=m\log(x/u_0)-x+u_0+v_0/\gamma$; $h(0^+)=-\infty$, $h(u_0)=v_0/\gamma>0$ and $h$ is unimodal with maximum at $\min\{m,u_0\}$, so the zero is unique and lies in $(0,\min\{m,u_0\})$. Proposition 2 of the source prints the conclusion "$u_\infty\in(0,m)$" with no hypothesis on the initial data, but its proof uses $u_0>0$ (for $\log u_0$) and $h(u_0)>0$, i.e. $v_0>0$; the page states these hypotheses explicitly because prey-axis starts violate the printed conclusion. This also makes $u_\infty$ a monotone function of $v_0$, and $u_\infty=l$ defines the separatrix $v_0=\alpha(u_0)$: above it the predator overshoots and drives the prey into the Allee trap, after which the slow flow takes $u$ to $0$. Below it, the prey recovers slowly toward its carrying capacity and the entry–exit map $u_\infty\mapsto u_E$ combined with the fast map back to $\mathcal C_0$ yields a return map whose fixed points correspond to relaxation oscillations. Fenichel theory (Theorem 1) covers the normally hyperbolic parts of $\mathcal C_0$ away from $u=m$, and the entry–exit function handles the passage through that non-hyperbolic point.

## Depends on

- [Bazykin–Berezovskaya trajectories](../../is-solution.md)
- [Fast predation first integral](../../first-integral-2.md)
- [Fast collapse curve](../../collapse-threshold.md)
- [Leading-order entry–exit relation](../../is-entry-exit-pair.md)

## Proof depends on

- [Fast approach to the prey axis](../../tendsto-prey-axis.md)
- [Conservation during fast predation](../../first-integral-eq-2.md)
- [Fast limit for positive initial data](../../fast-limit.md)
- [Level curve through the Allee point](../../collapse-threshold-sub.md)
- [Fast collapse criterion](../../fast-collapse.md)
- [Sign of the fast collapse curve](../../collapse-threshold-sign.md)
- [Fenichel persistence](../../../../systems-biology/enzyme-kinetics/total-and-reverse-qssa/persistence-of-normally-hyperbolic-critical-manifolds.md) on normally hyperbolic segments in local slow–fast coordinates.
- The entry–exit theorem for slow passage through $u=m$.
- Existence, uniqueness and endpoint asymptotics of the exit root in $(m,1)$.

## Sources

- J. Borsotti, M. Sensi, "A geometric analysis of the Bazykin-Berezovskaya predator-prey model with Allee effect in an economic framework", *Nonlinear Analysis: Real World Applications* 89 (2026), 104534, Theorem 1 (Fenichel), Propositions 1–3 (Proposition 2 with its proof's hypotheses $u_0>0$, $v_0>0$ made explicit) and the entry–exit relation of Section 3, <https://doi.org/10.1016/j.nonrwa.2025.104534> (preprint arXiv:2504.10355).
