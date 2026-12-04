# Optimal strategy-proof protocols have threshold pricing

With [discrete types and regular distributions](ascending-auction-protocols-with-discrete-types.md), where each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, every optimal strategy-proof protocol has threshold pricing: a winner pays $\min\{\theta_i' \in \Theta_i : \tilde y(\theta_i', \theta_{-i}) = i\}$ and a loser pays $0$. $K_i \ge 2$ is stated here explicitly; the source's argument uses $\eta_i(\theta^1_i) < 0$.

## Proof sketch

Losers pay $0$ by winner-payment. For winners, induct on $k$; $\theta^1_i$ never wins. Suppose the formula holds for $\theta^1_i, \dots, \theta^k_i$ and fix $\theta_{-i}$. If $\theta^k_i$ wins, then $\theta^{k+1}_i$ wins by monotonicity, and strategy-proofness in both directions forces equal payments, so $\theta^{k+1}_i$ pays the same threshold. If $\theta^{k+1}_i$ loses it pays $0$. In these two cases $\theta^{k+1}_i$ is indifferent between its own play and imitating $\theta^k_i$ against $\theta_{-i}$. In the remaining case $\theta^k_i$ loses and $\theta^{k+1}_i$ wins, so the threshold is $\theta^{k+1}_i$; strategy-proofness gives $\tilde t_i(\theta^{k+1}_i, \theta_{-i}) \le \theta^{k+1}_i$, and a strict inequality would make the local downward incentive constraint of $\theta^{k+1}_i$ slack in expectation (since every $\theta_{-i}$ has positive probability and the other cases give equality), contradicting the binding local downward constraints of a revenue-maximizing DSIC auction in [optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md), which the protocol induces. The protocol's induced direct mechanism is BIC with voluntary participation; a strategy-proof protocol, whose bidders can always secure no win and no payment, induces a DSIC one, and an optimal one is then a revenue-maximizing DSIC auction, since the revenue-maximizing DSIC and BIC auctions earn the same. So the payment is $\theta^{k+1}_i$.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

- [Optimal strategy-proof protocols are winner-paying](optimal-strategy-proof-protocols-are-winner-paying.md)
- [Strategy-proof protocols have monotone allocation rules](strategy-proof-protocols-have-monotone-allocation-rules.md)
- [Optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 8 and its proof (pp. 455–456).
