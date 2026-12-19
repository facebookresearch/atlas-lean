# Top trading cycles for housing markets

In a housing market with $n$ agents, each owning one house and having strict preferences over all houses, the top
trading cycles algorithm (each agent points to the owner of its favorite remaining house; agents on cycles trade and
leave; repeat) terminates after at most $n$ rounds. Its output is the unique strict-core allocation (Roth and
Postlewaite). The mechanism that selects it (the Core mechanism) is strategyproof, and it is the only mechanism for
housing markets that is Pareto optimal, individually rational and strategyproof (Ma). Here a mechanism maps each
profile of reported strict preferences to an allocation, with no monetary transfers, and strategyproof means
dominant-strategy incentive compatible when each agent's type is its strict preference order and its utility for an
allocation is $U_i$ of the house it receives, for any function $U_i$ that represents its true order on houses
($U_i(h) > U_i(h')$ exactly when it prefers $h$ to $h'$). Equivalently, no agent obtains a house it strictly prefers by
misreporting, whatever the others report; this does not depend on the representing functions chosen.

## Proof depends on

- [Termination](ttc-remaining-nat-card.md): no agent remains after $n$ rounds
- [The algorithm takes at most `Nat.card A` rounds](ttc-rounds-le.md)
- [Top trading cycles gives the unique strict-core allocation](../allocation-through-exchange-cycles/ttc-unique-strict-core.md)
- [Ma’s characterization of the Core mechanism](../allocation-through-exchange-cycles/ma-core-mechanism-characterization.md)

## Expansion

The termination page shows that no agent remains after $n$ rounds; the bound on the number of rounds alone would not, since that number is an infimum and would be zero if the algorithm never stopped. Individual strategyproofness is proved directly in Lean, as `ttcAllocation_strategyproof` in `MathlibExt.GameTheory.Matching.TradingCycleStrategyproof`. Separate pages state Roth and Postlewaite’s strict-core theorem and Ma’s characterization. The remaining proof work is to explain why the cycle exchanges produce the only strict-core allocation and why Pareto optimality, individual rationality, and strategyproofness force a mechanism to select that allocation at every profile.

## Depends on

- [Shapley-Scarf housing markets](shapley-scarf-housing-markets.md)
- [Dominant-strategy incentive compatibility](../../mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md)
- [TTC allocation](ttc-allocation.md)

## Sources

- F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §14.3 (the top trading cycles algorithm and the result of Roth and Postlewaite), Theorem 14.16 (Roth, 1982) and Theorem 14.17 (Ma, 1994). <https://www.cse.unsw.edu.au/~haziz/comsoc.pdf>
