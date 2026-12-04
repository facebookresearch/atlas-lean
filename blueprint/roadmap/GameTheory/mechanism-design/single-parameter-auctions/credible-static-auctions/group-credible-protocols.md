# Group-credible protocols

In the [credible-protocol framework](credible-protocols.md), let $\Lambda$ be a partition of the agents into groups $\lambda$ that share their observations after the auction. Given a promised profile $(S_0, S_N)$, an auctioneer strategy $\hat S_0$ is *$\Lambda$-safe* if for every group $\lambda \in \Lambda$ and every type profile $\theta_N$ there is a single $\hat\theta_{-\lambda}$ with $o_i(\hat S_0, S_N, \theta_N)$ $= o_i(S_0, S_N, (\theta_\lambda, \hat\theta_{-\lambda}))$ for every $i \in \lambda$; write $S^\Lambda_0(S_0, S_N)$ for these strategies. A protocol is *$\Lambda$-credible* if

$$S^G_0 \in \arg\max_{S_0 \in S^\Lambda_0(S^G_0, S_N)} \mathbb{E}_{\theta_N}\big[u_0(S_0, S_N, \theta_N)\big].$$

One explanation must serve the whole group. For the finest partition, $\Lambda$-credibility is credibility.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 5.1, Definitions 18–19 and the remarks after Proposition 5 (pp. 446–447).
