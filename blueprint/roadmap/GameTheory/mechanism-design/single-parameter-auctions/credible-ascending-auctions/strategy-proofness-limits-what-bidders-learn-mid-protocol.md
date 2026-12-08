# Strategy-proofness limits what bidders learn mid-protocol

Let a protocol with [discrete types](ascending-auction-protocols-with-discrete-types.md), where each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, be optimal and strategy-proof, and let $h$ be a history in an information set $I_i$ of bidder $i$. Take $\theta_i, \theta_i' \in \Theta^h_i$, $\theta_j \in \Theta^h_j$ and $\theta_{N \setminus \{i,j\}} \in \Theta^h_{N \setminus \{i,j\}}$ (in the notation of [type sets consistent with past play](type-sets-consistent-with-past-play.md)). If $j$ wins at $(\theta_i, \theta_j, \theta_{N \setminus \{i,j\}})$ but not at $(\theta_i', \theta_j, \theta_{N \setminus \{i,j\}})$, then for every $\theta_j' > \theta_j$ there is $h' \in I_i$ with $\theta_j' \in \Theta^{h'}_j$ and $\theta_{N \setminus \{i,j\}} \in \Theta^{h'}_{N \setminus \{i,j\}}$. $K_i \ge 2$ is stated here explicitly; the source's argument uses $\eta_i(\theta^1_i) < 0$.

## Proof sketch

Suppose not, for some $\theta_j' > \theta_j$. Let the bidders other than $i$ and $j$ play as $\theta_{N \setminus \{i,j\}}$, and let $i$ play as $\theta_i'$ until he meets $I_i$ and as $\theta_i$ from then on. If type $\theta_j'$ imitates $\theta_j$, play passes through $I_i$, so $j$ wins at the threshold price for $(\theta_i, \theta_{N \setminus \{i,j\}})$, which is at most $\theta_j < \theta_j'$, a positive surplus. If $\theta_j'$ plays truthfully, play does not pass through $I_i$, so $j$ either wins at the threshold for $(\theta_i', \theta_{N \setminus \{i,j\}})$, which exceeds $\theta_j$ because $j$ loses there with $\theta_j$ and the allocation rule is monotone, or loses with surplus $0$. Either way $\theta_j'$ gains by imitating $\theta_j$, contradicting strategy-proofness.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Type sets consistent with past play](type-sets-consistent-with-past-play.md)

## Proof depends on

- [Optimal strategy-proof protocols have threshold pricing](optimal-strategy-proof-protocols-have-threshold-pricing.md)
- [Strategy-proof protocols have monotone allocation rules](strategy-proof-protocols-have-monotone-allocation-rules.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 10 and its proof (pp. 456–457).
