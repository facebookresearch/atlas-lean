# Uniqueness of the SIRS vaccination HJB solution

This page concerns the Hamilton-Jacobi-Bellman (HJB) equation of optimal SIRS vaccination. It asks whether the equation's semiconcave viscosity solution is unique and whether the feedback it generates is optimal, under conditions that make the closed-loop equation solvable.

Let $\beta, \gamma, \eta > 0$ (infection, recovery and immunity-loss rates) and let the vaccination rate $u(\cdot)$ take values in $U = [0,\overline{U}]$. An admissible control is a measurable $u : [0,\infty) \to U$. Normalized susceptible and infected fractions evolve by the SIRS dynamics with $R = 1 - S - I$,

$$S' = -\beta S I - u S + \eta(1 - S - I), \qquad I' = \beta S I - \gamma I,$$

on $\mathcal{M} = \{(s,i) \in (0,1)^2 : s + i < 1\}$, which is invariant. $(S^{x,u}, I^{x,u})$ denotes the trajectory of an admissible control $u$ started at $x = (s,i) \in \mathcal{M}$. A social planner minimizes $\int_0^\infty e^{-rt} C(S(t), I(t), u(t))\,dt$ with discount $r > 0$, where the running cost $C : \mathcal{M} \times U \to [0,\infty)$ is continuous, bounded, strictly convex in $u$, Lipschitz and uniformly semiconcave in $(s,i)$.

Here Lipschitz in $(s,i)$ means $|C(s,i,u) - C(s',i',u)| \le K|(s,i)-(s',i')|$ for a constant $K$ independent of $u$. A function $f$ on $\mathcal{M}$ is semiconcave if, for some $K > 0$, $\mu f(x) + (1-\mu) f(y) - f(\mu x + (1-\mu) y) \le K \mu (1-\mu) |x - y|^2$ for all $x, y \in \mathcal{M}$ and $\mu \in [0,1]$. $C$ is uniformly semiconcave when $C(\cdot,\cdot,u)$ satisfies this with $K$ independent of $u$. A function is locally semiconcave on $\mathcal{M}$ if each point of $\mathcal{M}$ has a neighbourhood on which it is semiconcave.

For $x = (s,i) \in \mathcal{M}$, let $J(s,i;u) = \int_0^\infty e^{-rt} C(S^{x,u}(t), I^{x,u}(t), u(t))\,dt$ be the discounted cost of $u$ from $(s,i)$. The value function is $V(x) = \inf_u J(s,i;u)$, where the infimum is over admissible controls. Let $b(x,u) = (-\beta s i - u s + \eta(1-s-i),\ \beta s i - \gamma i)$, and let $Dv$ denote the gradient. The HJB equation is

$$r v(x) = \inf_{u \in U}\big\{\langle b(x,u), Dv(x)\rangle + C(x,u)\big\}, \qquad x \in \mathcal{M}.$$

For $v : \mathcal{M} \to \mathbb{R}$, the superdifferential $D^+v(x)$ is the set of $p \in \mathbb{R}^2$ with $v(y) \le v(x) + \langle p, y - x\rangle + o(|y-x|)$ as $y \to x$. The subdifferential $D^-v(x)$ is the set of $p$ with $v(y) \ge v(x) + \langle p, y-x\rangle + o(|y-x|)$. The function $v$ is a viscosity solution of the HJB equation if, for all $x \in \mathcal{M}$, $r v(x) \le \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for every $p \in D^+v(x)$ and $r v(x) \ge \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for every $p \in D^-v(x)$. Let

$$U^\star(s,i,p_s) = \operatorname*{argmin}_{u \in U}\{C(s,i,u) - u\,s\,p_s\},$$

which is single-valued and continuous by strict convexity.

For semiconcave $v$, the right partial derivative of $v$ in $s$ is $\partial^+_s v(s,i) = \lim_{h \to 0^+} \big(v(s+h,i) - v(s,i)\big)/h$, which exists by semiconcavity. Given $\widetilde U^\star(s,i) = U^\star(s,i,\partial^+_s v(s,i))$, the closed-loop equation driven by $\widetilde U^\star$ is

$$S' = -\beta S I - \widetilde U^\star(S,I)\,S + \eta(1 - S - I), \qquad I' = \beta S I - \gamma I.$$

In other words, $X' = m(X)$ for $X = (S,I)$, with $m(x) = b(x, \widetilde U^\star(x))$ on $\mathcal{M}$ and $m = 0$ off $\mathcal{M}$. Fix $T > 0$. A regular Lagrangian flow of the equation is a map $X(t;x)$ such that, for Lebesgue-a.e. $x \in \mathbb{R}^2$, $t \mapsto X(t;x)$ is an absolutely continuous solution on $[0,T]$ of $\frac{d}{dt}X(t;x) = m(X(t;x))$ with $X(0;x) = x$. The flow is optimal for the initial condition $x = (s,i)$ if the feedback control $u(t) = \widetilde U^\star(X(t;x))$ satisfies $J(s,i;u) = V(s,i)$. Here $\partial_s \widetilde U^\star$ is the distributional partial derivative of $\widetilde U^\star$ in $s$, $(\cdot)^+$ denotes the positive part, and $L^\infty(\mathcal{M})$ is the space of essentially bounded functions on $\mathcal{M}$.

**Theorem.** Let $v : \mathcal{M} \to \mathbb{R}_+$ be a bounded, non-negative, semiconcave viscosity solution of the HJB equation. Suppose that $(s,i,p_s) \mapsto U^\star(s,i,p_s)$ is locally Lipschitz and that $\big(s\,\partial_s \widetilde U^\star\big)^+ \in L^\infty(\mathcal{M})$ for $\widetilde U^\star(s,i) = U^\star(s,i,\partial^+_s v(s,i))$. Then the regular Lagrangian flow of the closed-loop equation driven by $\widetilde U^\star$ is optimal for a.e. initial condition, and $V$ is the unique bounded locally semiconcave viscosity solution of the HJB equation.

## Sources

- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal vaccination in a SIRS epidemic model", Economic Theory 77 (2024), 49–74, <https://doi.org/10.1007/s00199-022-01475-9>. Published version of arXiv:2206.03284, cited next; locators there refer to the arXiv version.
- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal Vaccination in a SIRS Epidemic Model", arXiv (2022). Corollary 3.7. <https://doi.org/10.48550/arXiv.2206.03284>
