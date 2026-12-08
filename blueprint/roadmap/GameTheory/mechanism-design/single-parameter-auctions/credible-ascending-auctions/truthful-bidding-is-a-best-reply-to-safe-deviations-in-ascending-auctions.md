# Truthful bidding is a best reply to safe deviations in ascending auctions

In a pruned [ascending auction](ascending-auction-protocols-with-discrete-types.md), for every bidder $i$ and every safe auctioneer strategy $S'_0$ in the sense of [credible protocols](../credible-static-auctions/credible-protocols.md), $S_i$ is a best response to $(S'_0, S_{-i})$.

## Proof sketch

Fix a type $\theta_i$ and the first message after which $S_i(\theta_i)$ and a deviation act differently. (1) If the deviation quits, it yields $0$ since $S'_0$ is safe, while truthful play yields at least $0$ by orderliness and threshold pricing. (2) If truthful play quits and the deviation accepts, the deviation's observation, by pruning, equals the observation of some type $\theta'_i$ playing truthfully against $S'_0$, and since $S'_0$ is safe this equals the observation under the rule-following auctioneer at some $(\theta'_i, \theta'_{-i})$ consistent with reaching the message. If $i$ wins there, orderliness and the fact that $\theta_i$ quits give $\tilde y(\theta_i, \theta'_{-i}) \neq i$, so threshold pricing makes the price exceed $\theta_i$; in either case the deviation does not profit. (3) If both accept with different actions, both end with a win at the offered price, since $S'_0$ is safe.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.1, Lemma 3 and its proof (pp. 454–455).
