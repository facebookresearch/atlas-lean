# Strategy-proofness limits what bidders learn mid-protocol, source generality

Let a protocol with [discrete types](ascending-auction-protocols-with-discrete-types.md) be optimal and strategy-proof, and let $h$ be a history in an information set $I_i$ of bidder $i$. Take $\theta_i, \theta_i' \in \Theta^h_i$, $\theta_j \in \Theta^h_j$ and $\theta_{N \setminus \{i,j\}} \in \Theta^h_{N \setminus \{i,j\}}$ (in the notation of [type sets consistent with past play](type-sets-consistent-with-past-play.md)). If $j$ wins at $(\theta_i, \theta_j, \theta_{N \setminus \{i,j\}})$ but not at $(\theta_i', \theta_j, \theta_{N \setminus \{i,j\}})$, then for every $\theta_j' > \theta_j$ there is $h' \in I_i$ with $\theta_j' \in \Theta^{h'}_j$ and $\theta_{N \setminus \{i,j\}} \in \Theta^{h'}_{N \setminus \{i,j\}}$.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Type sets consistent with past play](type-sets-consistent-with-past-play.md)

## Proof depends on

- [Strategy-proofness limits what bidders learn mid-protocol](strategy-proofness-limits-what-bidders-learn-mid-protocol.md)

## Expansion

The missing step is the case of a bidder with a single value, $K_i = 1$, where $\Theta_i = \{0\}$ and $\eta_i(\theta^1_i) = 0$; the [version with at least two values](strategy-proofness-limits-what-bidders-learn-mid-protocol.md) covers the rest. For such a bidder the expansion must prove the statement directly, for instance by showing that strategy-proofness forces him to pay nothing at every profile and that he can be removed from the protocol without changing outcomes or incentives.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5, Proposition 10 (pp. 456–457).
