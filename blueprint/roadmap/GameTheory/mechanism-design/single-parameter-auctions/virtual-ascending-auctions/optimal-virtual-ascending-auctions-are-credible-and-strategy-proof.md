# Optimal virtual ascending auctions are credible and strategy-proof

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md) with regular distributions $F_N$, not necessarily symmetric, every optimal pruned [virtual ascending auction](virtual-ascending-auctions.md) is [credible](../credible-static-auctions/credible-protocols.md) and strategy-proof. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1). Communicating privately, the auctioneer could safely deviate to equalize the prices that bidders face (provided $\Theta_i$ and $\Theta_j$ overlap enough); nonetheless, it is incentive-compatible for her to follow the rules.

## Depends on

- [Virtual ascending auctions](virtual-ascending-auctions.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)
- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)

## Proof depends on

- [Optimal ascending auctions are credible and strategy-proof](../credible-ascending-auctions/optimal-ascending-auctions-are-credible-and-strategy-proof.md)

## Expansion

The source says the proof of the symmetric case needs only small modifications, using that the allocation maximizes virtual value wherever that proof used orderliness. A good expansion

- proves strategy-proofness of a virtual ascending auction, adapting the lemma that ascending auctions are strategy-proof to virtual-value scoring;
- adapts the best-reply lemma for safe deviations, so that each bidder's strategy is a best response to every safe deviation of the auctioneer; and
- concludes as in the symmetric case that a profitable safe deviation, openly committed to, would give a Bayes incentive-compatible protocol with voluntary participation and strictly higher revenue, contradicting optimality.

In the source's proof for ascending auctions, orderliness enters in two ways. First, it gives that a bidder's payoff is nonnegative when he follows his strategy; here threshold pricing gives the same, since a virtual ascending auction charges a winner the least type at which he still wins and a loser nothing (Clause 2 of the definition). Second, it gives that a type who quits at a history does not win against any opponent profile consistent with reaching it; here this is the quitting rule itself, under which a bidder who quits is not called again, does not win and pays nothing (Clause 4(c)). The same steps compare the threshold of a type that loses with its own type, which uses that the types of $i$ that win against a fixed $\theta_{-i}$ form an upper set; here this holds because the allocation gives the object to the bidder of largest positive virtual value with a fixed tie-breaking rule, and under regularity each $\eta_i$ is increasing. Each step of that proof that cites orderliness uses one of these three properties, so the proof applies unchanged.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Theorem 6, first part, and its proof in Appendix B.6.1 (p. 462).
