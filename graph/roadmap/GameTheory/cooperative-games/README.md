# Cooperative game theory

Cooperative game theory studies games in which coalitions of players can make binding agreements, and solution concepts such as the core and the Shapley value for dividing a coalition's worth.

- [Finite coalitional games and the Shapley value](finite-coalitional-games-and-shapley-value.md): a fourteen-week route from blocking coalitions to voting power and its computational cost.
- [Shapley value](shapley-value/README.md)
- [Non-atomic continuum games](non-atomic-continuum-games/README.md)
- [Weighted graph games](weighted-graph-games/README.md)
- [Envy-freeness as a comparison of sums](is-ef-iff-sum-ite-le.md)
- [Bondareva–Shapley theorem](bondareva-shapley-theorem/README.md)
- [Solution concepts of graph games (Deng-Papadimitriou)](solution-concepts-of-graph-games.md)
- [Fair division of indivisible goods](fair-division-of-indivisible-goods/README.md)
- [Nash bargaining solution](nash-bargaining-solution/README.md)
- [Cores and Approximate Cores](approximate-cores/README.md)
- [Cross-Monotonic Cost Sharing and Moulin Mechanisms](cross-monotonic-cost-sharing/README.md)
- [Exchange Economies and Welfare Theorems](exchange-economies/README.md)
- [Fisher Markets and Gross Substitutes](fisher-markets-and-gross-substitutes/README.md)
- [Multicast Cost Sharing](multicast-cost-sharing/README.md)
- [The Nucleolus and NTU Games](nucleolus-and-ntu-games/README.md)

## Coalitions and institutions: who may deviate?

A Nash deviation changes one player's strategy, with others fixed. A **blocking coalition** instead takes its members out together and divides the worth they can produce on their own. In a transferable-utility game the units of worth can be redistributed. An efficient division $x$ assigns the grand coalition's whole worth. A nonempty coalition $S$ can make *all* its members strictly better off exactly when $v(S)>\sum_{i\in S}x_i$: divide the positive surplus among them. Hence the [core](bondareva-shapley-theorem/is-core-allocation.md) consists of efficient divisions satisfying every coalition's lower bound. It is a set, not a rule for averaging contributions.

**One left glove, two right gloves.** Each of three people owns one glove: L owns a left and R and S each own a right. A coalition is worth $1$ if it can make a pair and $0$ otherwise. In particular both $\{L,R\}$ and $\{L,S\}$ are worth $1$; even the grand coalition can make only one pair. Singletons require nonnegative shares. Efficiency and the two pair constraints give $x_L+x_R+x_S=1$, $x_L+x_R\ge1$, $x_L+x_S\ge1$. Thus $x_R=x_S=0$, and $(1,0,0)$ satisfies the remaining constraints. This is the entire core.

The [Shapley value](shapley-value/shapley-formula.md) assigns each person their average marginal contribution on joining their predecessors in a uniformly random arrival order. The first completed pair creates the only unit of worth. If L comes second or third, L creates it (four of six orders). If L comes first, the next arrival creates it, R in order LRS and S in LSR. The value is $(2/3,1/6,1/6)$. Does it belong to the core? No: L and R get only $5/6$ between them and can divide $1$ to benefit both. Fairness by average contribution need not give stability against blocking.

**Change the institution, not the tastes.** Sell one object by sealed second-price bid to at least two bidders. Values are private; winning at price $p$ gives utility $v-p$, losing gives zero. Highest bid wins, with a fixed tie rule; the winner pays the highest other bid. Fix the other bids and call their maximum $h$. If $v>h$, bidding $v$ wins for a positive gain; a lower losing bid forgoes that gain. If $v<h$, bidding $v$ loses; overbidding to win would give a negative gain. At $v=h$ either outcome gives zero. No own bid can improve on truth in any case; many bids tie it for a particular $h$. This is [weak dominance](../mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-truthful-dominant.md), not a claim that everyone must bid truthfully or that the equilibrium is unique.

*Compare bids:* with value $3/2$ and rival bid $1$, bidding $3/2$ and bidding $2$ both yield $1/2$ in this auction. No distribution of rival bids entered the proof. In the [first-price exercise](../noncooperative-games/extensive-form-repeated-and-bayesian-games/README.md#timing-and-information-what-can-the-player-observe) your own bid sets your payment when you win, and changing the prior reverses a best response. The private-value, quasilinear and payment-rule assumptions explain the difference.

Reading: Osborne and Rubinstein (1994), §§13.1–13.2 and 14.4; Vickrey, [Counterspeculation, Auctions, and Competitive Sealed Tenders](https://ranger.uta.edu/~weems/NOTES6319/PAPERSTWO/vickrey.pdf) (1961).

## Related topics

- [Noncooperative games](../noncooperative-games/README.md): strategic games without binding agreements.
- [Linear programming](../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/README.md): LP duality, the tool behind the Bondareva–Shapley theorem.
- [Stable marriage problem](../../GraphTheory/matchings-and-flows/stable-marriage-problem/README.md): stable matchings, the core of the marriage game, found by the Gale–Shapley algorithm.

- [Convex games and marginal allocations](convex-games-and-marginal-allocations/README.md)

- [Voting games and pivotal power](voting-games-and-pivotal-power/README.md)

- [Dual games and group proportionality](dual-games-and-group-proportionality/README.md)

- [Cost of choosing sequences in fair division](choosing-sequence-cost/README.md)
