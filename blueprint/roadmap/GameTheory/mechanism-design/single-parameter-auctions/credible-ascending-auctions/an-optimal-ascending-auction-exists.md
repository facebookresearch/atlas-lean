# An optimal ascending auction exists

If the distributions of [discrete types](ascending-auction-protocols-with-discrete-types.md) are regular and symmetric, then there is an optimal ascending auction: with the optimal reserve $\rho^* = \min\{\theta^k_i : \eta_i(\theta^k_i) > 0\}$, every ascending auction has binding participation constraints for the lowest types and locally downward binding incentive constraints, and gives the good to a bidder of highest virtual value whenever that value is positive.

## Proof sketch

In an ascending auction threshold pricing charges a winning lowest type its own value, so a lowest type gets zero utility, and makes each type indifferent to imitating the next lower type, so the two families of constraints bind. With symmetric regular distributions the virtual value is the same increasing function for all bidders, so the orderly allocation with reserve $\rho^*$ gives the good to a bidder of highest positive virtual value. Under regularity the virtual values are increasing, so this is the optimal auction of [optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md), and it maximizes revenue among all BIC protocols.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Observation 3 (p. 442).
