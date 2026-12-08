# Every credible protocol has a pruned credible equivalent

In the [credible-protocol framework](credible-protocols.md), for every [credible](credible-protocols.md) Bayes incentive-compatible protocol $(G, S_N)$ there is a [pruned](pruned-protocols.md) protocol $(G', S'_N)$ that is credible and Bayes incentive-compatible, with the same outcome at every type profile.

## Proof sketch

Take the three transformations that build the pruned equivalent and show that each preserves credibility: a profitable safe deviation from the new protocol gives one from the old. After deleting unreached histories, the same deviation is safe in the old messaging game, since agents never take the deleted actions. After deleting singleton-action histories, the auctioneer makes the same deviation but first sends each agent the deleted information sets he would have met before the next message or before an outcome he can observe, which exists because the deviation was safe. After deleting outcome-irrelevant queries to an agent, she makes the same deviation and, just before choosing the outcome, completes for each agent whose observation would otherwise lack an innocent explanation the queries he would have received at the explaining profile; since his play there does not affect the outcome, the result is safe and earns the same.

## Depends on

- [Credible protocols](credible-protocols.md)
- [Pruned protocols](pruned-protocols.md)

## Proof depends on

- [Every Bayes incentive-compatible protocol has a pruned equivalent](every-bayes-incentive-compatible-protocol-has-a-pruned-equivalent.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.3, Proposition 2 (p. 435), and its proof in Appendix B.2 (pp. 450–451).
