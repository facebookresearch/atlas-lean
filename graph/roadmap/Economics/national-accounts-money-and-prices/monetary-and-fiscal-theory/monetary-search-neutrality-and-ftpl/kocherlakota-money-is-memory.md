# Kocherlakota money is memory

In random-matching economies, an allocation that agents achieve with money is also achievable with a public record of past actions, as long as the record does not reveal anything else that changes their best actions. So money is technologically equivalent to a limited form of memory, and memory can strictly improve on money.

**Setting.** An infinite-horizon environment with a continuum of agents, pairwise random matching, idiosyncratic preference and endowment shocks, and discount factor $\beta\in(0,1)$. In the *money* environment agents can transfer a durable intrinsically useless object, whose initial holdings are public, and observe only current partners' money holdings. In the *memory* environment there is no money but every agent observes the complete public history of all past actions of everyone. The real actions are the same in both, and with memory the partners of a match can also announce a transfer of fictitious balances. An allocation is *implementable* in an environment if it is the outcome of a subgame-perfect equilibrium there.

**Theorem (after Kocherlakota 1998).**

1. Take an equilibrium of the money environment in which every action depends only on the date, the current shocks and the money holdings of the two partners. Keep a public ledger of balances that starts with the initial holdings and records every announced transfer that overdraws no balance. If the monetary strategies, applied to the balances in the ledger, are optimal after every public history, then the allocation is implementable in the memory environment.
2. There exist environments and allocations implementable with memory that are not implementable with money.

**Remark.** The condition in 1 restricts what the record reveals. Suppose that an early action reveals a lasting property of an agent which money holdings do not show. A later partner who learns it may prefer another action than in the monetary equilibrium, and if no later payoffs depend on the partner's action, no punishment deters this. So in a general game memory alone does not reproduce every monetary allocation.

## Expansion

- Given a monetary equilibrium, define fictitious balances from the initial money holdings, taken as public, and the public record of past trades; memory lets agents compute each partner's balance exactly.
- Replicate the monetary strategies as functions of these computed balances. After a recorded deviation apply the monetary continuation at the resulting balances. Any other punishment, such as autarky, must itself be credible. Show that subgame perfection is preserved under the condition in 1.
- For strict dominance, exhibit an environment where efficient insurance requires conditioning on histories that money balances cannot encode. For example, let money be indivisible, let nobody hold more than one unit, and let a fraction of the agents strictly between $0$ and $1$ hold it. In every match a fresh, independent fair draw names one partner who can produce a good at the cost $c>0$ that is worth $v>c$ to the other.
- With memory, production in every match is an equilibrium outcome in this example if $\beta$ is close to $1$: whoever refuses is left in autarky for ever, and autarky is itself an equilibrium. With money it is not. At every date some agents hold money and some do not, and all have the same value from then on, because all matches are to lead to production. An agent who refuses keeps a holding that others have as well, is treated like them later and saves the cost.

## Depends on

- [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md)

## Proof depends on

None.

## Sources

- Narayana R. Kocherlakota, Money is memory, Journal of Economic Theory 81(2), 232-251, 1998: [doi:10.1006/jeth.1997.2357](https://doi.org/10.1006/jeth.1997.2357)
