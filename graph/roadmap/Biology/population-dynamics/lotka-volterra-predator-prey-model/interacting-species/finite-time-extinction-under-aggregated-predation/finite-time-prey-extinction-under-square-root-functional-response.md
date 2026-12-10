# Finite-time prey extinction under a square-root functional response

**Model.** With prey herd behaviour modelled by a square-root functional response, the scaled predator–prey system is

$$
\dot x = r x(1-x) - y\sqrt{x},\qquad \dot y = -\alpha y + \beta y\sqrt{x},\qquad x,y\ge 0,
$$

Here $r,\alpha,\beta>0$. A solution consists of real functions $x,y$ of real time, nonnegative and
satisfying the displayed differential equations at every $t\ge0$.

**Theorem (finite-time extinction of prey).** Every such solution with $0<x(0)\le1$, $y(0)>0$ and
$(r+2\alpha)\sqrt{x(0)}<y(0)$ has $x(T)=0$ for some $T>0$. For every choice of the positive
parameters. There exists a solution satisfying these initial conditions and reaching $x=0$ at such a
time. If $\alpha<\beta$, this same solution can be chosen so that $(x(t),y(t))$ does not converge
to $((\alpha/\beta)^2,r\alpha(\beta^2-\alpha^2)/\beta^3)$ as $t\to\infty$.

## Sources

- Kendall H. Bearden and Kwadwo Antwi-Fordjour, "On a Predator-Prey Model with Square Root Functional Response", *Journal of Applied Nonlinear Dynamics* 15 (2026), 401–408, <https://doi.org/10.5890/jand.2026.06.011>. Preprint version: arXiv:2307.06793 (2023), Section 2 (Theorems 2.1–2.2 recalling the original claims, Theorem 2.3 with its proof, Example 2.1, Remark 2.1), <https://doi.org/10.48550/arXiv.2307.06793>.
