# Allee collapse threshold of fast predation

This page concerns the fast predation phase of the fast–slow Bazykin–Berezovskaya predator–prey model with an Allee effect. It asks from which initial prey and predator levels the fast predation phase pushes the prey below the Allee threshold.

**Model.** Prey (resource) $u\in[0,1]$ and predator (production) $v\ge0$ evolve by

$$\dot u=-uv+\varepsilon\,u(u-l)(1-u),\qquad \dot v=-\gamma v(m-u),$$

with Allee threshold $0<l<1$, predator break-even prey level $m>0$, conversion ratio $\gamma>0$ and $0<\varepsilon\ll1$: predation is fast, prey growth slow. The overdot is the derivative with respect to the fast time $t$. The critical manifold is the prey axis $\mathcal C_0=\{v=0\}$.

**Fast subsystem ($\varepsilon=0$).** $\dot u=-uv$, $\dot v=-\gamma v(m-u)$. A trajectory starts at $(u_0,v_0)$, and $u_\infty$ is the limit of $u(t)$ as $t\to\infty$ along it. A start $\mathcal O(1)$ away from $\mathcal C_0$ is one whose distance from $\mathcal C_0$ does not shrink with $\varepsilon$. Let $\Gamma(u,v)=m\log u-u-v/\gamma$, where $\log$ is the natural logarithm.

**Proposition.** Assume $m>l$ and start $\mathcal O(1)$ away from $\mathcal C_0$. Then the fast predation phase drives the prey below the Allee threshold, $u_\infty\le l$, if and only if $v_0\ge\alpha(u_0)$, where $\alpha(u)=\gamma\big(m\log(u/l)-u+l\big)$ is the level curve of $\Gamma$ through $(l,0)$. If $m<(l-1)/\log l$, $\alpha$ is positive exactly on $(l,\tilde u)$ with $\tilde u\in(m,1)$ its unique zero there; if $m>(l-1)/\log l$, $\alpha>0$ exactly for $u_0>l$.

## Expansion

Because $\Gamma$ is constant along the fast subsystem, $u_\infty$ is a monotone function of $v_0$, and $u_\infty=l$ defines the separatrix $v_0=\alpha(u_0)$: above it the predator overshoots and drives the prey into the Allee trap, after which the slow flow takes $u$ to $0$.

## Sources

- J. Borsotti, M. Sensi, "A geometric analysis of the Bazykin-Berezovskaya predator-prey model with Allee effect in an economic framework", *Nonlinear Analysis: Real World Applications* 89 (2026), 104534, Section 3.4, Proposition 3, <https://doi.org/10.1016/j.nonrwa.2025.104534> (preprint arXiv:2504.10355).
