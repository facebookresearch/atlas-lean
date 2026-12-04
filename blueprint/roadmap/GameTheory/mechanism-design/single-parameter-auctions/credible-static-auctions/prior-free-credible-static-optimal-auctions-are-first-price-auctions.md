# Prior-free credible static optimal auctions are first-price auctions

In the [static private values auction model](static-auction-protocols-in-the-private-values-model.md), let a protocol be winner-paying and optimal. Then it is [prior-free credible](prior-free-credible-protocols.md) and static if and only if it is a first-price auction. Unlike the corresponding result for credibility, which holds almost everywhere, prior-free credibility pins down the payment rule at every type profile.

## Depends on

- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md)
- [Prior-free credible protocols](prior-free-credible-protocols.md)

## Proof depends on

- [First-price auctions are the credible static optimal auctions](first-price-auctions-are-the-credible-static-optimal-auctions.md)

## Expansion

The source proves that first-price auctions are prior-free credible "by inspection", and for the converse shows that a winner's payment depends only on his own type at every profile: otherwise, charging him the higher of two payments he makes at two profiles where he wins is an always-profitable safe deviation. It then says the same steps as for the credibility result establish a first-price auction. A good expansion writes out the inspection, verifies that the payment deviation is safe and always profitable, and carries out the remaining steps of the credibility proof with the payment function defined everywhere, checking that no step there relied on an almost-everywhere argument that prior-free credibility does not supply.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 5.2, Theorem 7 (p. 447), and its proof in Appendix B.7 (pp. 464–465).
