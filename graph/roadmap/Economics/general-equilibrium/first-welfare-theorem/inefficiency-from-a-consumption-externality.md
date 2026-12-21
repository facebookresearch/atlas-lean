# A consumption externality can make a competitive equilibrium Pareto inefficient

Agents $A$ and $B$ consume two goods and have endowments $e_A=(1,0)$ and $e_B=(0,1)$. For an allocation $x=(x_A,x_B)$ of nonnegative bundles, write $x_{ik}$ for agent $i$'s quantity of good $k$. The utilities are

$$
u_A(x)=x_{A1}+x_{A2}, \qquad u_B(x)=x_{B1}+x_{B2}-3x_{A2}.
$$

Agent $B$'s ranking of allocations depends on $A$'s consumption of good 2, not just on $B$'s own bundle.

At prices $p=(1,1)$, the allocation $x_A=(0,1)$, $x_B=(1,0)$ is a competitive equilibrium with this externality. Both markets clear. Each agent's bundle costs the full endowment value of $1$ and maximizes that agent's utility over the budget set with the other bundle fixed.

The equilibrium allocation is not Pareto efficient. Its utility pair in the order $(A,B)$ is $(1,-2)$. The feasible allocation $y_A=(1,0)$, $y_B=(0,1)$ is a Pareto improvement with utility pair $(1,1)$.

## Depends on

- [Exchange economy with allocation-dependent preferences](exchange-with-allocation-dependent-utilities.md)
- [Budget set of nonnegative bundles](../../consumer-theory/budget-sets/nonneg-budget-set.md)
- [Competitive equilibrium with consumption externalities](equilibrium-with-consumption-externalities.md)
- [Feasible allocation with free disposal](is-feasible.md)
- [Pareto efficiency with consumption externalities](pareto-efficiency-with-externalities.md)

## Proof depends on

- [Membership in a nonnegative budget set](../../consumer-theory/budget-sets/mem-nonneg-budget-set.md): the budget sets of both agents at the stated prices.
- [Best responses on a menu maximize the represented utility](../../choice-and-utility/outcomes-best-responses-and-welfare/best-responses-on-eq-utility-choice.md): each bundle maximizes its agent's utility on that budget set.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, externality example, line 3), for the example's economy and conventions only. The result is derived here from the definitions and the linked results; no external source is followed.
