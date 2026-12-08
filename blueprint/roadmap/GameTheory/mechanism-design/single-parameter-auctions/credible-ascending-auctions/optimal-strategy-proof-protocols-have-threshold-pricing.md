# Optimal strategy-proof protocols have threshold pricing

With [discrete types](ascending-auction-protocols-with-discrete-types.md) and distributions that need not be regular or symmetric, where each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, every optimal strategy-proof protocol has threshold pricing: a winner pays $\min\{\theta_i' \in \Theta_i : \tilde y(\theta_i', \theta_{-i}) = i\}$ and a loser pays $0$. $K_i \ge 2$ is stated here explicitly; the source's argument uses $\eta_i(\theta^1_i) < 0$.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

- [Optimal strategy-proof protocols are winner-paying](optimal-strategy-proof-protocols-are-winner-paying.md)
- [Strategy-proof protocols have monotone allocation rules](strategy-proof-protocols-have-monotone-allocation-rules.md)
- [Optimal auctions with finite value sets](optimal-auctions-with-finite-value-sets.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 8 and its proof (p. 456).
