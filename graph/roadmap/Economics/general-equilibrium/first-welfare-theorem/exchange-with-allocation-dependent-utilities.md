# Exchange economy with allocation-dependent preferences

Two agents $A$ and $B$ consume two goods. Write $X = \mathbb{R}_{\ge 0}^2$ for the set of bundles. An exchange economy with allocation-dependent preferences specifies, for each agent $i \in \{A,B\}$, an endowment $e_i \in X$ and a utility function $u_i : X \times X \to \mathbb{R}$.

The alternatives that each agent ranks are whole allocations $x = (x_A,x_B)$. Agent $i$ weakly prefers $x$ to $y$ exactly when $u_i(x) \ge u_i(y)$. The ranking is defined even for allocations that exceed the available resources. It may distinguish allocations in which the agent's own bundle is the same.

## Depends on

- [Preference induced by a utility function](../../choice-and-utility/outcomes-best-responses-and-welfare/of-utility.md)

## Proof depends on

None.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, lines 3 and 9), for the two-agent model and the use of whole allocations. The ranking convention is `Preference.ofUtility` in `library/Domains/Economics/Preference/OutcomeChoice.lean`, lines 96–100.
