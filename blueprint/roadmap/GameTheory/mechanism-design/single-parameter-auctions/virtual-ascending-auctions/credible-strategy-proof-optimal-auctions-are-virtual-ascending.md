# Credible strategy-proof optimal auctions are virtual ascending

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md) with regular and [interleaved](interleaved-type-distributions.md) distributions, every optimal, concise, pruned protocol that is [credible](../credible-static-auctions/credible-protocols.md) and strategy-proof is a [virtual ascending auction](virtual-ascending-auctions.md). With [optimal virtual ascending auctions being credible and strategy-proof](optimal-virtual-ascending-auctions-are-credible-and-strategy-proof.md), this characterizes the credible strategy-proof optimal auctions with asymmetric bidders. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1).

## Depends on

- [Interleaved type distributions](interleaved-type-distributions.md)
- [Virtual ascending auctions](virtual-ascending-auctions.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)
- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)

## Proof depends on

- [Structure of credible strategy-proof optimal protocols under interleaving](structure-of-credible-strategy-proof-optimal-protocols-under-interleaving.md)
- [Credible strategy-proof optimal auctions are ascending](../credible-ascending-auctions/credible-strategy-proof-optimal-auctions-are-ascending.md)
- [Optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md)

## Expansion

The source completes the proof by following the construction at the end of the symmetric case, which labels offered prices, accepting actions and quitting actions. A good expansion carries out that labelling with the structure result under interleaving, using the virtual-value allocation in place of orderliness, and checks each clause of a virtual ascending auction. An optimal strategy-proof protocol induces a revenue-maximizing DSIC auction, so by [optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md) a bidder wins only with a largest nonnegative virtual value, which under interleaving is the unique positive maximum.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Theorem 6, second part, and Appendix B.6.2 (pp. 445, 462–464).
