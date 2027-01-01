# Hart-Tirole commitment problem and foreclosure

An upstream monopolist that makes secret bilateral offers to competing downstream firms cannot commit to restrict total supply, so it earns only Cournot profit; vertical integration with one downstream firm, foreclosing the other, restores monopoly profit.

**Setting.** One upstream firm with unit cost $c\ge 0$ and two downstream firms that convert input one for one at zero cost and compete in quantities with inverse demand $P$, where $P^{\prime}<0$ and $P^{\prime}(Q)+qP^{\prime\prime}(Q)<0$ for $0\le q\le Q$ wherever the price is positive. Assume $P(0)>c$, a unique positive monopoly output $Q^m$, and a unique positive symmetric Cournot output $q^C$ at cost $c$. Each retailer has outside payoff zero and accepts a contract giving it exactly that payoff. The upstream firm offers each downstream firm a secret contract specifying a quantity and payment; downstream firms hold passive beliefs about the rival contract.

**Theorem (Hart and Tirole 1990).** In every equilibrium in pure contracts with passive beliefs, where each downstream firm sells the quantity contracted, each downstream firm receives $q^C$, total output is $2q^C>Q^m$, and upstream profit equals Cournot industry profit, strictly below monopoly profit $\pi^m$. If the upstream firm integrates with one downstream firm and refuses to supply the other, it earns $\pi^m$.

## Depends on

- [Upstream-downstream vertical chain](vertical-chain-model.md)

## Proof depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Expansion

- Under passive beliefs, each bilateral contract maximizes the joint profit of the upstream firm and that downstream firm, taking the rival quantity as given.
- That joint problem is $\max_{q_i}(P(q_i+q_j)-c)q_i$, the Cournot best response at cost $c$.
- A fixed point is the Cournot equilibrium, and uniqueness gives $q^C$ for both firms; Cournot industry profit is below $\pi^m$ because $2q^C>Q^m$.
- Integration removes the opportunism: the integrated firm serves the market alone at $Q^m$.

## Sources

- Oliver Hart and Jean Tirole, Vertical integration and market foreclosure, Brookings Papers on Economic Activity: Microeconomics 1990, 205-286: [doi:10.2307/2534783](https://doi.org/10.2307/2534783)
