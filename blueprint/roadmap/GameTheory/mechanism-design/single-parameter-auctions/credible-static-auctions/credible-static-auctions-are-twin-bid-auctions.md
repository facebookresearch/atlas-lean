# Credible static auctions are twin-bid auctions

In the independent private values auction setting, let the protocol be contestable. If it is a twin-bid auction, then it is credible and static. If it is credible and static, then it is a twin-bid auction almost everywhere. No symmetry, regularity, optimality or winner-paying assumption is needed. Twin-bid auctions include first-price auctions, all-pay auctions when the object is costless to provide, and first-price auctions with entry fees, where $b^L_i$ is the entry fee.

## Proof sketch

In a twin-bid auction a safe deviation can only charge each bidder one of the two amounts his own bid names, so following the rules is optimal for the auctioneer. Conversely, pay-as-bid gives each winner's payment as a function of his own type; the same countable-subfamily and monotone-convergence argument, applied to losers' payments, shows that a loser's payment depends only on his own type, and further safe deviations, together with contestability, yield the remaining twin-bid clauses (Appendix B.3).

## Depends on

- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md)
- [Credible protocols](credible-protocols.md)

## Proof depends on

- [Credible static auctions are pay-as-bid](credible-static-auctions-are-pay-as-bid.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.1, Definitions 9–10, Theorem 3 and its proof in Appendix B.
