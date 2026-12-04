# First-price auctions are the credible static optimal auctions

In the independent private values auction setting, assume the value distributions are symmetric ($f_i = f_j$) and regular (the [virtual valuation](../../optimal-auctions-and-virtual-valuations/virtual-value.md) $\theta - (1 - F_i(\theta))/f_i(\theta)$ strictly increasing), and let the protocol be winner-paying and optimal. If it is a first-price auction, then it is credible and static. If it is credible and static, then it is a first-price auction almost everywhere.

## Proof sketch

In a first-price auction every safe deviation that sells the object charges some bidder his own bid, so none earns more than following the rules. Conversely, credibility and staticity give pay-as-bid payments; optimality makes the lowest type's participation constraint bind, so the bids can be taken nonnegative, and pins down the allocation; with symmetric regular distributions the winner almost surely has the highest type and hence the highest bid.

## Depends on

- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md)
- [Virtual valuation](../../optimal-auctions-and-virtual-valuations/virtual-value.md)

## Proof depends on

- [Credible static auctions are pay-as-bid](credible-static-auctions-are-pay-as-bid.md)
- [Payment formula](../../myerson-s-lemma-and-revenue-equivalence/payment-formula.md)
- [Myerson's revenue identity](../../optimal-auctions-and-virtual-valuations/integral-payment-mul-density.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.1, Definitions 7–8 and Theorem 2 with its proof.
