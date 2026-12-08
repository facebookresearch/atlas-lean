# Credible strategy-proof optimal auctions are ascending, source generality

If the distributions of [discrete types](ascending-auction-protocols-with-discrete-types.md) are regular and symmetric and a pruned protocol is optimal, concise, orderly, credible and strategy-proof, then it is an ascending auction. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1).

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

- [Credible strategy-proof optimal auctions are ascending](credible-strategy-proof-optimal-auctions-are-ascending.md)

## Expansion

The missing step is the case of a bidder with a single value, $K_i = 1$, where $\Theta_i = \{0\}$ and $\eta_i(\theta^1_i) = 0$; the [version with at least two values](credible-strategy-proof-optimal-auctions-are-ascending.md) covers the rest. For such a bidder the expansion must prove the statement directly, for instance by showing that strategy-proofness forces him to pay nothing at every profile and that he can be removed from the protocol without changing outcomes or incentives.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Theorem 4, second part (p. 442), and Appendix B.5.
