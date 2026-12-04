# Twin-bid auctions that switch winners twice are not strategy-proof

In the [static private values auction model](static-auction-protocols-in-the-private-values-model.md), call a protocol *strategy-proof* if for every bidder $i$, every strategy profile $S'_{-i}$ of the others and every type $\theta_i$, $S_i(\theta_i)$ maximizes $i$'s expected utility

$$
\mathbb{E}_{\theta_{-i}}[u_i(\sigma_i, S'_{-i}(\theta_{-i}), \theta_i)]
$$

over interim strategies $\sigma_i$. Suppose there are types $\theta_i < \theta'_i < \theta^{\prime\prime}_i$ $< \theta^{\prime\prime\prime}_i$ of bidder $i$ and profiles $\theta_{-i}, \theta'_{-i}$ of the others such that $i$ loses at $(\theta_i, \theta_{-i})$, wins at $(\theta'_i, \theta_{-i})$, loses at $(\theta^{\prime\prime}_i, \theta'_{-i})$ and wins at $(\theta^{\prime\prime\prime}_i, \theta'_{-i})$. Then no twin-bid auction with these features is strategy-proof. So a twin-bid auction in which a bidder's winning switches on at two different values, as in a first-price auction against different opponents, cannot be strategy-proof.

## Proof sketch

With private values, strategy-proofness means each type prefers its own allocation and payment, at every fixed profile of the others' actions, to those of every other type. At a fixed profile, a type that loses cannot be better off than a higher type that wins, so winning is monotone in the own type; hence $i$ loses at $(\theta_i, \theta'_{-i})$ and wins at $(\theta^{\prime\prime\prime}_i, \theta_{-i})$. Type $\theta'_i$ not mimicking $\theta_i$ at $\theta_{-i}$ gives $\tilde t_i(\theta'_i, \theta_{-i})$ $- \tilde t_i(\theta_i, \theta_{-i}) \le \theta'_i$, and type $\theta^{\prime\prime}_i$ not mimicking $\theta^{\prime\prime\prime}_i$ at $\theta'_{-i}$ gives $\theta^{\prime\prime}_i$ $\le \tilde t_i(\theta^{\prime\prime\prime}_i, \theta'_{-i})$ $- \tilde t_i(\theta^{\prime\prime}_i, \theta'_{-i})$. In a twin-bid auction a bidder's payment depends only on his own bid and on whether he wins, and strategy-proofness makes two types with the same allocation at the same profile pay the same; so $\tilde t_i(\theta_i, \theta_{-i})$ $= \tilde t_i(\theta_i, \theta'_{-i})$ $= \tilde t_i(\theta^{\prime\prime}_i, \theta'_{-i})$ and $\tilde t_i(\theta^{\prime\prime\prime}_i, \theta'_{-i})$ $= \tilde t_i(\theta^{\prime\prime\prime}_i, \theta_{-i})$ $= \tilde t_i(\theta'_i, \theta_{-i})$. Substituting gives $\theta^{\prime\prime}_i \le \tilde t_i(\theta'_i, \theta_{-i})$ $- \tilde t_i(\theta_i, \theta_{-i}) \le \theta'_i$, contradicting $\theta'_i < \theta^{\prime\prime}_i$.

## Depends on

- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.1, Definition 11 and Proposition 3 (p. 436), and its proof in Appendix B.4 (p. 453).
