# Pareto efficiency with consumption externalities

Let $A,B$ have endowments $e_A,e_B$ of two goods and utilities $u_A,u_B$ on whole allocations. An allocation $x = (x_A,x_B)$ is feasible exactly when both bundles are nonnegative and $x_A+x_B \le e_A+e_B$ coordinatewise.

An allocation $x$ is **Pareto efficient** if and only if it is feasible and there is no feasible allocation $y = (y_A,y_B)$ such that

$$
u_i(y) \ge u_i(x) \quad \text{for both agents } i,
\qquad
u_j(y) > u_j(x) \quad \text{for at least one agent } j.
$$

Such a $y$ is a Pareto improvement on $x$. Each agent compares the two complete allocations, not just the two bundles assigned to that agent.

## Depends on

- [Exchange economy with allocation-dependent preferences](exchange-with-allocation-dependent-utilities.md)
- [Feasible allocation with free disposal](is-feasible.md)

## Proof depends on

None.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, lines 3 and 9), for the comparison of whole allocations.
- ATLAS, `library/Domains/Economics/FirstWelfare.lean`, lines 62–66 and 78–84, for free disposal and the Pareto criterion. Here each utility takes the whole allocation as its argument.
