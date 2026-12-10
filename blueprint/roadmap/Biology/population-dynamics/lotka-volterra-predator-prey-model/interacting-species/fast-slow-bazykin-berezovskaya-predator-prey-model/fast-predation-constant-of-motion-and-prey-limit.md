# Fast predation constant of motion and prey limit

This page concerns the fast predation phase of the fast–slow Bazykin–Berezovskaya predator–prey model. It asks which quantity the fast subsystem conserves, and where the prey level settles once fast predation has run its course.

**Model.** Prey (resource) $u\in[0,1]$ and predator (production) $v\ge0$ evolve by

$$\dot u=-uv+\varepsilon\,u(u-l)(1-u),\qquad \dot v=-\gamma v(m-u),$$

with Allee threshold $0<l<1$, predator break-even prey level $m>0$, conversion ratio $\gamma>0$ and $0<\varepsilon\ll1$: predation is fast, prey growth slow. The overdot is the derivative with respect to the fast time $t$.

**Fast subsystem ($\varepsilon=0$).** $\dot u=-uv$, $\dot v=-\gamma v(m-u)$. A trajectory starts at the initial data $(u_0,v_0)$, and $u_\infty$, the limit prey level, is the limit of $u(t)$ as $t\to\infty$ along it. Here $\log$ is the natural logarithm.

**Proposition.** For the fast subsystem, $\Gamma(u,v)=m\log u-u-v/\gamma$ is a constant of motion on $\{u>0\}$, and for initial data with $u_0>0$ and $v_0>0$ the limit prey level satisfies $u_\infty\in(0,\min\{m,u_0\})$.

## Expansion

The positivity hypotheses are needed: every point of the prey axis $\{v=0\}$ is an equilibrium of the fast subsystem, so a start $(u_0,0)$ with $u_0\ge m$ has $u_\infty=u_0\notin(0,m)$, and $u_0=0$ gives $u_\infty=0$. Differentiating $\Gamma$ along the flow gives $m\dot u/u-\dot u-\dot v/\gamma=-mv+uv+v(m-u)=0$. Since $v$ tends to $0$, setting $\Gamma(u_0,v_0)=\Gamma(u_\infty,0)$ gives $m\log(u_\infty/u_0)=u_\infty-u_0-v_0/\gamma$, so $u_\infty$ is the zero in $(0,u_0)$ of $h(x)=m\log(x/u_0)-x+u_0+v_0/\gamma$; $h(0^+)=-\infty$, $h(u_0)=v_0/\gamma>0$ and $h$ is unimodal with maximum at $\min\{m,u_0\}$, so the zero is unique and lies in $(0,\min\{m,u_0\})$. Proposition 2 of the source prints the conclusion "$u_\infty\in(0,m)$" with no hypothesis on the initial data, but its proof uses $u_0>0$ (for $\log u_0$) and $h(u_0)>0$, i.e. $v_0>0$; the page states these hypotheses explicitly because prey-axis starts violate the printed conclusion.

## Sources

- J. Borsotti, M. Sensi, "A geometric analysis of the Bazykin-Berezovskaya predator-prey model with Allee effect in an economic framework", *Nonlinear Analysis: Real World Applications* 89 (2026), 104534, Section 3.2, Proposition 2 (with its proof's hypotheses $u_0>0$, $v_0>0$ made explicit), <https://doi.org/10.1016/j.nonrwa.2025.104534> (preprint arXiv:2504.10355).
