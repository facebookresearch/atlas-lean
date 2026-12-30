# Competitive equilibrium with consumption externalities

Consider two agents $A,B$ with endowments $e_A,e_B$ of two goods and utilities $u_A,u_B$ on whole allocations. For an allocation $x = (x_A,x_B)$, write $x[i \leftarrow z]$ for the allocation that replaces agent $i$'s bundle by $z$ and leaves the other bundle unchanged.

A price vector $p \in \mathbb{R}^2$ and an allocation $x$ form a **competitive equilibrium with consumption externalities** if and only if:

- $p \ge 0$ coordinatewise and $p \ne 0$;
- both markets clear: $x_A + x_B = e_A + e_B$;
- for each $i \in \{A,B\}$, the bundle $x_i$ is a best response on the budget set $B_i(p) = \{z \in \mathbb{R}_{\ge 0}^2 : p \cdot z \le p \cdot e_i\}$. That is, $x_i \in B_i(p)$ and $u_i(x) \ge u_i(x[i \leftarrow z])$ for every $z \in B_i(p)$.

The individual comparison does not require $x[i \leftarrow z]$ to clear markets.

## Depends on

- [Exchange economy with allocation-dependent preferences](exchange-with-allocation-dependent-utilities.md)
- [Budget set of nonnegative bundles](../../consumer-theory/budget-sets/nonneg-budget-set.md)
- [Best responses on a menu of own actions](../../choice-and-utility/outcomes-best-responses-and-welfare/best-responses-on.md)

## Proof depends on

None.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, lines 3 and 9), for market clearing and the comparison with the other bundle fixed.
- ATLAS, `library/Domains/Economics/FirstWelfare.lean`, lines 71–76, for the price and endowment-value conventions only; `library/Domains/Economics/Preference/OutcomeChoice.lean`, lines 116–122, for best responses on a menu.
