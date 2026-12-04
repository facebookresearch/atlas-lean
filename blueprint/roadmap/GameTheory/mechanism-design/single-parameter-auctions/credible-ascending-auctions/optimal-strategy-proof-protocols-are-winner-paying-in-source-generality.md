# Optimal strategy-proof protocols are winner-paying, source generality

With [discrete types and regular distributions](ascending-auction-protocols-with-discrete-types.md), every optimal strategy-proof protocol is winner-paying: whenever $\tilde y(\theta_N) \neq i$, $\tilde t_i(\theta_N) = 0$.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

- [Optimal strategy-proof protocols are winner-paying](optimal-strategy-proof-protocols-are-winner-paying.md)

## Expansion

The missing step is the case of a bidder with a single value, $K_i = 1$, where $\Theta_i = \{0\}$ and $\eta_i(\theta^1_i) = 0$; the [version with at least two values](optimal-strategy-proof-protocols-are-winner-paying.md) covers the rest. For such a bidder the expansion must prove the statement directly, for instance by showing that strategy-proofness forces him to pay nothing at every profile and that he can be removed from the protocol without changing outcomes or incentives.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5, Proposition 6 (p. 455).
