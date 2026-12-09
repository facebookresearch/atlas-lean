# SIRS vaccination value function solves HJB

This page concerns the minimal discounted cost of optimal vaccination in an SIRS epidemic, viewed as a function of the initial state. It asks how regular that function is and which Hamilton-Jacobi-Bellman (HJB) equation it satisfies in the viscosity sense.

Let $\beta, \gamma, \eta > 0$ (infection, recovery and immunity-loss rates) and let the vaccination rate $u(\cdot)$ take values in $U = [0,\overline{U}]$. An admissible control is a measurable $u : [0,\infty) \to U$. Normalized susceptible and infected fractions evolve by the SIRS dynamics with $R = 1 - S - I$,

$$S' = -\beta S I - u S + \eta(1 - S - I), \qquad I' = \beta S I - \gamma I,$$

on $\mathcal{M} = \{(s,i) \in (0,1)^2 : s + i < 1\}$, which is invariant. $(S^{x,u}, I^{x,u})$ denotes the trajectory of an admissible control $u$ started at $x = (s,i) \in \mathcal{M}$. A social planner minimizes $\int_0^\infty e^{-rt} C(S(t), I(t), u(t))\,dt$ with discount $r > 0$, where the running cost $C : \mathcal{M} \times U \to [0,\infty)$ is continuous, bounded, strictly convex in $u$, Lipschitz and uniformly semiconcave in $(s,i)$.

Here Lipschitz in $(s,i)$ means $|C(s,i,u) - C(s',i',u)| \le K|(s,i)-(s',i')|$ for a constant $K$ independent of $u$. A function $f$ on $\mathcal{M}$ is semiconcave if, for some $K > 0$, $\mu f(x) + (1-\mu) f(y) - f(\mu x + (1-\mu) y) \le K \mu (1-\mu) |x - y|^2$ for all $x, y \in \mathcal{M}$ and $\mu \in [0,1]$. $C$ is uniformly semiconcave when $C(\cdot,\cdot,u)$ satisfies this with $K$ independent of $u$.

For $x = (s,i) \in \mathcal{M}$, let $J(s,i;u) = \int_0^\infty e^{-rt} C(S^{x,u}(t), I^{x,u}(t), u(t))\,dt$. The value function is $V(x) = \inf_u J(s,i;u)$, where the infimum is over admissible controls. Let $b(x,u) = (-\beta s i - u s + \eta(1-s-i),\ \beta s i - \gamma i)$, and let $Dv = (v_s, v_i)$ denote the gradient.

For $v : \mathcal{M} \to \mathbb{R}$, the superdifferential $D^+v(x)$ is the set of $p \in \mathbb{R}^2$ with $v(y) \le v(x) + \langle p, y - x\rangle + o(|y-x|)$ as $y \to x$. The subdifferential $D^-v(x)$ is the set of $p$ with $v(y) \ge v(x) + \langle p, y-x\rangle + o(|y-x|)$. The function $v$ is a viscosity subsolution of the HJB equation below if $r v(x) \le \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for all $x \in \mathcal{M}$ and $p \in D^+v(x)$. It is a viscosity supersolution if $r v(x) \ge \inf_{u \in U}\{\langle b(x,u), p\rangle + C(x,u)\}$ for all $x \in \mathcal{M}$ and $p \in D^-v(x)$. It is a viscosity solution if it is both.

**Theorem.** $V$ is semiconcave on $\mathcal{M}$, and is a viscosity solution of

$$r v(x) = \inf_{u \in U}\big\{\langle b(x,u), Dv(x)\rangle + C(x,u)\big\}, \qquad x \in \mathcal{M}.$$

## Expansion

Semiconcavity of $V$ comes from the semiconcavity and Lipschitz continuity of the cost together with smoothness of the dynamics, as in the stationary version of standard results for exit-free infinite-horizon problems.

## Sources

- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal vaccination in a SIRS epidemic model", Economic Theory 77 (2024), 49–74, <https://doi.org/10.1007/s00199-022-01475-9>. Published version of arXiv:2206.03284, cited next; locators there refer to the arXiv version.
- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal Vaccination in a SIRS Epidemic Model", arXiv (2022). Theorem 3.1. <https://doi.org/10.48550/arXiv.2206.03284>
