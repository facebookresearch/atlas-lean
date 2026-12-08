# Prior-free credible strategy-proof optimal auctions are ascending

In the [discrete-type auction model](ascending-auction-protocols-with-discrete-types.md) with regular and symmetric distributions, let a pruned protocol be optimal. If it is an ascending auction, then it is [prior-free credible](../credible-static-auctions/prior-free-credible-protocols.md) and strategy-proof. If, in addition, it is concise and orderly, and it is prior-free credible and strategy-proof, then it is an ascending auction. So the weaker requirement of prior-free credibility still pins down the ascending auction. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1).

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Prior-free credible protocols](../credible-static-auctions/prior-free-credible-protocols.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)

## Proof depends on

- [Optimal ascending auctions are credible and strategy-proof](optimal-ascending-auctions-are-credible-and-strategy-proof.md)
- [With finitely many types credible protocols are prior-free credible](../credible-static-auctions/with-finitely-many-types-credible-protocols-are-prior-free-credible.md)
- [Credible strategy-proof optimal auctions are ascending](credible-strategy-proof-optimal-auctions-are-ascending.md)

## Expansion

The first claim follows from optimal ascending auctions being credible and strategy-proof and from credible protocols with finitely many types being prior-free credible. For the second, the source says the proof of the credibility result already shows that an optimal, orderly, concise, strategy-proof protocol that is not an ascending auction has a safe deviation that is always profitable. A good expansion checks that claim step by step: that the safe deviation built in the proof of winner-pooling, and those used in the structure lemma and the final labelling, never lower revenue at any type profile and raise it at some profile, so that each step's conclusion holds under prior-free credibility.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 5.2, Theorem 8 (p. 447), and its proof in Appendix B.8 (p. 465).
