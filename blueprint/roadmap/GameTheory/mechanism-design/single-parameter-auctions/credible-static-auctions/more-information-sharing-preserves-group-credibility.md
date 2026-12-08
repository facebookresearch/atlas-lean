# More information sharing preserves group credibility

In the [credible-protocol framework](credible-protocols.md), if the partition $\Lambda$ is coarser than $\Lambda'$ and a protocol is [$\Lambda'$-credible](group-credible-protocols.md), then it is $\Lambda$-credible. Sharing more information never undermines the auctioneer's incentives, and sharing less never restores them.

## Proof sketch

It suffices that $S^\Lambda_0(S^G_0, S_N) \subseteq S^{\Lambda'}_0(S^G_0, S_N)$, since maximizing over a smaller set that contains $S^G_0$ keeps it a maximizer. Take $\hat S_0$ that is $\Lambda$-safe, a group $\lambda' \in \Lambda'$ and a type profile $\theta_N$. Some $\lambda \in \Lambda$ contains $\lambda'$; let $\hat\theta_{-\lambda}$ explain the observations of all of $\lambda$. Then $(\hat\theta_{-\lambda}, \theta_{\lambda \setminus \lambda'})$ explains the observations of all of $\lambda'$, so $\hat S_0$ is $\Lambda'$-safe.

## Depends on

- [Group-credible protocols](group-credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 5.1, Proposition 5 and its proof (pp. 446–447).
