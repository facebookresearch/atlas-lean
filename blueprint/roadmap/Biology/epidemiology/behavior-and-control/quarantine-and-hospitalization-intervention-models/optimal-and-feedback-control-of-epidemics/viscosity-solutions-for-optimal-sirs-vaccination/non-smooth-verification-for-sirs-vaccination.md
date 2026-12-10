# Non-smooth verification for SIRS vaccination

This page concerns optimal vaccination in an SIRS epidemic. It gives a sufficient check for optimality when the Hamilton-Jacobi-Bellman (HJB) equation has no smooth solution, by comparing a semiconcave viscosity sub- or supersolution with the value function and with the cost of a candidate feedback control.

Let $\beta, \gamma, \eta > 0$ (infection, recovery and immunity-loss rates) and let the vaccination rate $u(\cdot)$ take values in $U = [0,\overline{U}]$. An admissible control is a measurable $u : [0,\infty) \to U$. Normalized susceptible and infected fractions evolve by the SIRS dynamics with $R = 1 - S - I$,

$$S' = -\beta S I - u S + \eta(1 - S - I), \qquad I' = \beta S I - \gamma I,$$

on $\mathcal{M} = \{(s,i) \in (0,1)^2 : s + i < 1\}$, which is invariant. $(S^{x,u}, I^{x,u})$ denotes the trajectory of an admissible control $u$ started at $x = (s,i) \in \mathcal{M}$. A social planner minimizes $\int_0^\infty e^{-rt} C(S(t), I(t), u(t))\,dt$ with discount $r > 0$, where the running cost $C : \mathcal{M} \times U \to [0,\infty)$ is continuous, bounded, strictly convex in $u$, Lipschitz and uniformly semiconcave in $(s,i)$.

Here Lipschitz in $(s,i)$ means $|C(s,i,u) - C(s',i',u)| \le K|(s,i)-(s',i')|$ for a constant $K$ independent of $u$. A function $f$ on $\mathcal{M}$ is semiconcave if, for some $K > 0$, $\mu f(x) + (1-\mu) f(y) - f(\mu x + (1-\mu) y) \le K \mu (1-\mu) |x - y|^2$ for all $x, y \in \mathcal{M}$ and $\mu \in [0,1]$. $C$ is uniformly semiconcave when $C(\cdot,\cdot,u)$ satisfies this with $K$ independent of $u$.

For $x = (s,i) \in \mathcal{M}$, let $J(s,i;u) = \int_0^\infty e^{-rt} C(S^{x,u}(t), I^{x,u}(t), u(t))\,dt$ be the discounted cost of $u$ from $(s,i)$. Let $V(x) = \inf_u J(s,i;u)$ be the value function, where the infimum is over admissible controls. An admissible control $u^\star$ is optimal from $(s,i)$ if $J(s,i;u^\star) = V(s,i)$. Let $b(x,u) = (-\beta s i - u s + \eta(1-s-i),\ \beta s i - \gamma i)$, and let $Dv$ denote the gradient. The HJB equation is

$$r v(x) = \inf_{u \in U}\big\{\langle b(x,u), Dv(x)\rangle + C(x,u)\big\}, \qquad x \in \mathcal{M}.$$

For $v : \mathcal{M} \to \mathbb{R}$, the superdifferential $D^+v(x)$ is the set of $p \in \mathbb{R}^2$ with $v(y) \le v(x) + \langle p, y - x\rangle + o(|y-x|)$ as $y \to x$. The subdifferential $D^-v(x)$ is the set of $p$ with $v(y) \ge v(x) + \langle p, y-x\rangle + o(|y-x|)$. The function $v$ is a viscosity subsolution of the HJB equation if $r v(x) \le \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for all $x \in \mathcal{M}$ and $p \in D^+v(x)$. It is a viscosity supersolution if $r v(x) \ge \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for all $x \in \mathcal{M}$ and $p \in D^-v(x)$. It is a viscosity solution if it is both. Let

$$U^\star(s,i,p_s) = \operatorname*{argmin}_{u \in U}\{C(s,i,u) - u\,s\,p_s\},$$

which is single-valued and continuous by strict convexity.

For semiconcave $v$, the right and left partial derivatives of $v$ in $s$ are $\partial^\pm_s v(s,i) = \lim_{h \to 0^\pm} \big(v(s+h,i) - v(s,i)\big)/h$, and both exist by semiconcavity. Set $\partial^*_s v(x) = \{\partial^+_s v(x), \partial^-_s v(x)\}$, and let $U^\star(s,i,\partial^*_s v(s,i))$ denote the set $\{U^\star(s,i,\partial^+_s v(s,i)),\ U^\star(s,i,\partial^-_s v(s,i))\}$.

**Theorem.** Let $v : \mathcal{M} \to \mathbb{R}_+$ be semiconcave, bounded and non-negative. If $v$ is a viscosity subsolution then $v \le V$. If $v$ is a viscosity supersolution and an admissible control $u^\star$ with trajectory $(S^\star, I^\star)$ from $(s,i)$ satisfies $u^\star(t) \in U^\star\big(S^\star(t), I^\star(t), \partial^*_s v(S^\star(t), I^\star(t))\big)$ for a.e. $t$, then $v(s,i) \ge J(s,i;u^\star)$ at the starting point $(s,i)$. If $v$ is moreover a viscosity subsolution (so a viscosity solution), then $v(s,i) = V(s,i)$ and $u^\star$ is optimal.

## Expansion

Semiconcave functions have nonempty convex superdifferentials equal to the convex hull of reachable gradients and are differentiable almost everywhere. A supersolution can therefore be evaluated along trajectories using reachable gradients, and a chain rule along absolutely continuous curves then compares $v$ with the cost of $u^\star$. The subsolution half uses a comparison with every admissible control. A supersolution alone only bounds the cost of $u^\star$ from above (a large constant is a supersolution), so optimality needs both halves. Only the $s$-derivative enters the minimization because vaccination acts on the susceptible equation alone, which is why the feedback depends on $\partial_s v$.

## Sources

- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal vaccination in a SIRS epidemic model", Economic Theory 77 (2024), 49–74, <https://doi.org/10.1007/s00199-022-01475-9>. Published version of arXiv:2206.03284, cited next; locators there refer to the arXiv version.
- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal Vaccination in a SIRS Epidemic Model", arXiv (2022). Theorem 3.3 and the paragraph after its proof. <https://doi.org/10.48550/arXiv.2206.03284>
