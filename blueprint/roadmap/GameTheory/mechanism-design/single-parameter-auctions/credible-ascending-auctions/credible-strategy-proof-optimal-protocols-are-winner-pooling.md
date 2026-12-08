# Credible strategy-proof optimal protocols are winner-pooling

If the distributions of [discrete types](ascending-auction-protocols-with-discrete-types.md) are symmetric and regular, each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, and a pruned protocol is optimal, orderly, credible and strategy-proof, then it is winner-pooling in the sense of [type sets consistent with past play](type-sets-consistent-with-past-play.md). Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1); $K_i \ge 2$ is stated here explicitly, and the source's argument uses it.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Type sets consistent with past play](type-sets-consistent-with-past-play.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)

## Proof depends on

- [Optimal strategy-proof protocols have threshold pricing](optimal-strategy-proof-protocols-have-threshold-pricing.md)
- [Strategy-proofness limits what bidders learn mid-protocol](strategy-proofness-limits-what-bidders-learn-mid-protocol.md)

## Expansion

The source proves this by contradiction: at a first history $h^*$ where winner-pooling fails, with $i^*$ to play, some type $\theta^*_{i^*}$ in $W^{h^*}_{i^*}$ acts differently from the lowest winning type, and the auctioneer can extract $\theta^*_{i^*}$ instead of the threshold from that type. The deviation is an explicit three-stage algorithm that simulates nemesis types against each bidder, keeps a best offer, uses cousins of histories in the same information set to continue each simulation consistently, and ends by selling to the bidder with the highest type at a price at least the original one. A good expansion

- defines the simulation and cousin subroutines and the nemesis $\psi(i)$ with $i$-equivalent types (16);
- proves that the deviation leaves the allocation unchanged (orderliness, footnote 39) and never lowers payments, with a strict gain at $(\theta^*_{i^*}, \theta^{h^*}_{-i^*})$, using threshold pricing;
- proves that it is safe: each bidder's observation matches some type profile under the rule-following auctioneer, with the existence of cousins coming from the result that strategy-proofness limits what bidders learn mid-protocol, and with removed bidders seeing a losing, zero-payment observation; and
- concludes that the protocol is not credible.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 11, footnotes 38–39 and its proof (pp. 457–460).
