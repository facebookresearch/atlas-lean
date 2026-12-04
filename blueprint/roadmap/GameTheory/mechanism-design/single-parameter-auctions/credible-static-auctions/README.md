# Credible static auctions

In the independent private values model with symmetric regular value distributions on $[0,1]$, a revenue-maximizing, winner-paying auction protocol is credible and static if and only if it is, almost everywhere, a first-price auction: an auctioneer who can deviate from the announced rules whenever every bidder's observation still has an innocent explanation has no profitable safe deviation from a first-price auction, and every other static optimal protocol admits one.

## Idea

Bidders see only their own messages, whether they win, and what they pay. In a sealed-bid format whose winner's payment depends on the other bids, the auctioneer can claim that a losing bid was higher than it was and charge the winner more, which the winner cannot distinguish from an honest outcome. Credibility therefore forces pay-as-bid: in a credible static protocol a winner pays an amount that depends on his own type only, and optimality then pins the protocol down as a first-price auction.

## Statements

- [First-price auctions are the credible static optimal auctions](first-price-auctions-are-the-credible-static-optimal-auctions.md): the main statement.
- [Credible protocols](credible-protocols.md): protocols, the auctioneer's messaging game, safe deviations and credibility.
- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md): the auction setting and the classes of protocols.
- [Credible static auctions are pay-as-bid](credible-static-auctions-are-pay-as-bid.md): the step every characterization uses.
- [Credible static auctions are twin-bid auctions](credible-static-auctions-are-twin-bid-auctions.md): the characterization without optimality, symmetry or winner-paying.
- [Twin-bid auctions that switch winners twice are not strategy-proof](twin-bid-auctions-that-switch-winners-twice-are-not-strategy-proof.md): static credibility and strategy-proofness conflict.
- [Pruned protocols](pruned-protocols.md): removing redundant parts of a game tree.
- [Every Bayes incentive-compatible protocol has a pruned equivalent](every-bayes-incentive-compatible-protocol-has-a-pruned-equivalent.md): pruning loses nothing for incentives.
- [Every credible protocol has a pruned credible equivalent](every-credible-protocol-has-a-pruned-credible-equivalent.md): pruning loses nothing for credibility.
- [Credibility is a promise-keeping equilibrium of the messaging game](credibility-is-a-promise-keeping-equilibrium-of-the-messaging-game.md): credibility as an equilibrium.
- [Safe deviations from a safe deviation are safe](safe-deviations-from-a-safe-deviation-are-safe.md): promise-keeping equilibria.
- [Safe deviations can reorder queries](safe-deviations-can-reorder-queries.md): deviations before the end.
- [Randomization does not make a protocol credible](randomization-does-not-make-a-protocol-credible.md): mixed protocols.
- [Group-credible protocols](group-credible-protocols.md): agents who share information.
- [More information sharing preserves group credibility](more-information-sharing-preserves-group-credibility.md): coarser groups.
- [Prior-free credible protocols](prior-free-credible-protocols.md): credibility without beliefs.
- [With finitely many types credible protocols are prior-free credible](with-finitely-many-types-credible-protocols-are-prior-free-credible.md): finite types.
- [Prior-free credible static optimal auctions are first-price auctions](prior-free-credible-static-optimal-auctions-are-first-price-auctions.md): the static case.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Sections 2–3.1 and 5 and Appendices B.1–B.2 and B.7–B.8.
