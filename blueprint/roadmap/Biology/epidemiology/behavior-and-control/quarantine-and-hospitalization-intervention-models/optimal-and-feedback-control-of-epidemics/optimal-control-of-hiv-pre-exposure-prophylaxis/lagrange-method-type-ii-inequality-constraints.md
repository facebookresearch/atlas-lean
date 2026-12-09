# Lagrange method, Type II inequality constraints

This page concerns stochastic optimal control, such as the control of HIV pre-exposure prophylaxis (PrEP), under a pathwise budget: an inequality bounding an integral of the state and control almost surely. It asks when solving a penalised unconstrained problem with a random Lagrange multiplier solves the constrained problem.

**Setting.** On a probability space carrying a Brownian motion $B$ with its generated filtration $(\mathcal F_t)_{t\in[0,T]}$, a state process $X$ evolves by a stochastic differential equation driven by $B$ and controlled by an adapted control $u$. For the PrEP problem, $X = (S, I, C, A, E)$ consists of the susceptibles $S$, HIV-infected individuals without AIDS symptoms $I$, individuals in the chronic stage $C$, individuals with AIDS clinical symptoms $A$ and PrEP users $E$ of the controlled stochastic HIV/PrEP model, and $u(t) \in [0,1]$ is the additional fraction of susceptibles put on PrEP. A control is admissible if the state equation has a unique strong solution under it and its cost

$$J(u) = \mathbb{E}\Big[\int_0^T f(t,X(t),u(t))\,dt\Big]$$

is finite; for the PrEP problem $f = w_1 I + w_2 u^2$ with weights $w_1, w_2 > 0$. Let $M$ be a given continuous function of $(t, X, u)$ with $\mathbb{E}\big[\int_0^T M(t,X(t),u(t))\,dt\big] < \infty$ for every admissible $u$, and write $\int_0^T M\,dt$ for $\int_0^T M(t,X(t),u(t))\,dt$. The constrained problem minimises $J(u)$ over admissible controls subject to $\int_0^T M\,dt \le 0$ almost surely. A random multiplier $\mu$ is an $\mathcal F_T$-measurable random variable with $\mathbb{E}[\mu] < \infty$. For such $\mu$, the penalised unconstrained problem minimises

$$J_\mu(u) = \mathbb{E}\Big[\int_0^T f(t,X(t),u(t))\,dt + \mu\int_0^T M(t,X(t),u(t))\,dt\Big]$$

over admissible controls with no constraint, and $u^\ast_\mu$ denotes a control attaining this minimum.

**Theorem.** Suppose the penalised unconstrained problem with random multiplier $\mu$ is solvable by $u^\ast_\mu$. Then, for an inequality constraint $\int_0^T M\,dt \le 0$ almost surely (Type II), if some $\mu_0$ with $\mu_0 \ge 0$ almost surely makes $u^\ast_{\mu_0}$ attain the constraint with equality, $u^\ast_{\mu_0}$ solves the constrained problem.

## Expansion

This theorem is the stochastic analogue of weak duality: if the penalised optimum happens to be feasible, no feasible control can beat it, since it beats every control on the penalised objective and the penalty vanishes on the feasible set. A budget such as $S(t)u(t) \le \mathcal{V}$ is handled this way after relaxing it to an expected or pathwise integral constraint.

## Sources

- Jasmina Ɖorđević, Kristina Rognlien Dahl, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection for a jump model", Journal of Mathematical Biology 89 (2024), 55, <https://doi.org/10.1007/s00285-024-02151-3>. Published version of arXiv:2009.03594, cited next; locators there refer to the arXiv version.
- Kristina Rognlien Dahl, Jasmina Djordjević, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection", arXiv:2009.03594 (2020), Theorem 5.6, <https://doi.org/10.48550/arXiv.2009.03594>.
