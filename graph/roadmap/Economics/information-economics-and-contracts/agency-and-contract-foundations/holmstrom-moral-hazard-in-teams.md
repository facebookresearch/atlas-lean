# Holmström's Moral Hazard in Teams Theorem

Consider a team of $n\ge 2$ agents. Agent $i$ chooses an effort $a_i\ge 0$ at cost $v_i(a_i)$, where $v_i$ is strictly increasing, convex and differentiable with $v_i(0)=0$, and output $x(a)$ is strictly increasing, concave and differentiable in the effort profile $a=(a_1,\dots,a_n)$, with $x(0)=0$. Under a sharing rule $s$, agent $i$ receives $s_i\bigl(x(a)\bigr)-v_i(a_i)$. Let $a^*$ be an efficient effort profile with $a_i^*\gt 0$ for every $i$.

1. (Impossibility.) There is no budget-balanced profile of differentiable sharing rules under which $a^*$ is a Nash equilibrium.

2. (Budget breaking.) Choose numbers $b_i\ge v_i(a_i^*)$ with $b_1+\dots+b_n=x(a^*)$, and set $s_i(x)=b_i$ when $x\ge x(a^*)$ and $s_i(x)=0$ otherwise. These sharing rules satisfy $\sum_i s_i(x)\le x$ for every $x$, and $a^*$ is a Nash equilibrium under them.

Efficient incentives in a team therefore require that the team's output not always be shared out in full: a party outside the team must be able to absorb part of the output.

## Depends on

- [Principal–Agent Moral Hazard Model](principal-agent-moral-hazard-model.md)
- [Existence of a mixed Nash equilibrium](../../../GameTheory/noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Principal–Agent Moral Hazard Model](principal-agent-moral-hazard-model.md)

## Expansion

A proof must show that at a Nash equilibrium with interior efforts each agent's first-order condition $s_i'\bigl(x(a^*)\bigr)\,\partial_i x(a^*)=v_i'(a_i^*)$ holds, that efficiency gives $\partial_i x(a^*)=v_i'(a_i^*)\gt 0$, hence $s_i'\bigl(x(a^*)\bigr)=1$ for every $i$, and that differentiating the budget identity gives $\sum_i s_i'=1$, whereas the equalities above make this sum equal to $n\ge 2$. For the second part it must check that the numbers $b_i$ exist because efficiency gives $x(a^*)-\sum_i v_i(a_i^*)\ge x(0)=0$, and that no agent gains by lowering effort (output falls below $x(a^*)$ and the share drops to zero) or by raising it (the share stays $b_i$ while the cost rises).

## Sources

- Bengt Holmström, "Moral Hazard in Teams", *The Bell Journal of Economics* 13(2):324–340, 1982, [doi:10.2307/3003457](https://doi.org/10.2307/3003457).
