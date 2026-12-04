# Optimal strategy-proof protocols are winner-paying

With [discrete types and regular distributions](ascending-auction-protocols-with-discrete-types.md), where each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, every optimal strategy-proof protocol is winner-paying: whenever $\tilde y(\theta_N) \neq i$, $\tilde t_i(\theta_N) = 0$. $K_i \ge 2$ is stated here explicitly; the source's argument uses $\eta_i(\theta^1_i) < 0$.

## Proof sketch

Losers never pay a positive amount: if $\tilde y(\theta_i, \theta_{-i}) \neq i$ and $\tilde t_i(\theta_i, \theta_{-i}) > 0$, then, when the others play as $\theta_{-i}$, type $\theta_i$ gains by switching to the strategy that guarantees no win and no payment, contradicting strategy-proofness. The same comparison shows that every type's payoff is at least $0$ against every $\theta_{-i}$. An optimal strategy-proof protocol induces a revenue-maximizing DSIC auction (see below), so by [optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md), since $\eta_i(\theta^1_i) < 0$, $\theta^1_i$ never wins, and its participation constraint binds; its payoff is then $-\tilde t_i(\theta^1_i, \theta_{-i}) \ge 0$ for every $\theta_{-i}$ with expectation $0$, and every $\theta_{-i}$ has positive probability, so $\tilde t_i(\theta^1_i, \cdot) = 0$. Finally, if $\tilde y(\theta_i, \theta_{-i}) \neq i$ and $\tilde t_i(\theta_i, \theta_{-i}) < 0$, then $\theta^1_i$, who also loses and pays $0$ there, would gain by imitating $\theta_i$ against $\theta_{-i}$. The protocol's induced direct mechanism is BIC with voluntary participation; a strategy-proof protocol, whose bidders can always secure no win and no payment, induces a DSIC one, and an optimal one is then a revenue-maximizing DSIC auction, since the revenue-maximizing DSIC and BIC auctions earn the same.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

- [Optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 6 and its proof (p. 455). 
