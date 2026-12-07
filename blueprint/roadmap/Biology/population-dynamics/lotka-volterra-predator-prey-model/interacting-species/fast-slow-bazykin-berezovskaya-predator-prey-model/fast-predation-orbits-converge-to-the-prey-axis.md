# Fast predation orbits converge to the prey axis

This page concerns the fast predation phase of the fast–slow Bazykin–Berezovskaya predator–prey model, in which predation is fast and prey growth slow. It asks where the trajectories of the model's fast subsystem end up.

**Model.** Prey (resource) $u\in[0,1]$ and predator (production) $v\ge0$ evolve by

$$\dot u=-uv+\varepsilon\,u(u-l)(1-u),\qquad \dot v=-\gamma v(m-u),$$

with Allee threshold $0<l<1$, predator break-even prey level $m>0$, conversion ratio $\gamma>0$ and $0<\varepsilon\ll1$: predation is fast, prey growth slow. The overdot is the derivative with respect to the fast time $t$. The critical manifold is the prey axis $\mathcal C_0=\{v=0\}$, the set of equilibria of the fast subsystem.

**Fast subsystem ($\varepsilon=0$).** $\dot u=-uv$, $\dot v=-\gamma v(m-u)$.

**Proposition.** For the fast subsystem, every trajectory converges to $\mathcal C_0$.

## Expansion

Since $\dot u\le0$ and $\dot u+\dot v/\gamma\le0$, both coordinates have limits, and integrability forces the limit $v_\infty$ of $v$ to be $v_\infty=0$.

## Sources

- J. Borsotti, M. Sensi, "A geometric analysis of the Bazykin-Berezovskaya predator-prey model with Allee effect in an economic framework", *Nonlinear Analysis: Real World Applications* 89 (2026), 104534, Section 3.2 (fast subsystem), Proposition 1, <https://doi.org/10.1016/j.nonrwa.2025.104534> (preprint arXiv:2504.10355).
