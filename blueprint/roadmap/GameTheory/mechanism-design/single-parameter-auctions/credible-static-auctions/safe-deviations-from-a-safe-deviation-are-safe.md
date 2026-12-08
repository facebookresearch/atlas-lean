# Safe deviations from a safe deviation are safe

In the [credible-protocol framework](credible-protocols.md), write $S^*_0(S_0, S_N)$ for the auctioneer strategies that are safe relative to the promised profile $(S_0, S_N)$. If $S'_0 \in S^*_0(S_0, S_N)$, then $S^*_0(S'_0, S_N) \subseteq S^*_0(S_0, S_N)$. Hence if $(S'_0, S_N)$ is a Bayes–Nash equilibrium of the messaging game restricted to $S^*_0(S_0, S_N)$, it is also one of the messaging game restricted to $S^*_0(S'_0, S_N)$: any equilibrium of the messaging game becomes a promise-keeping one by promising it.

## Proof sketch

Let $S''_0$ be safe relative to $(S'_0, S_N)$, and fix an agent $i$ and a type profile $\theta_N$. There is $\hat\theta_{-i}$ with $o_i(S''_0, S_N, \theta_N)$ $= o_i(S'_0, S_N, (\theta_i, \hat\theta_{-i}))$, and since $S'_0$ is safe relative to $(S_0, S_N)$, applied at the profile $(\theta_i, \hat\theta_{-i})$, there is $\hat\theta'_{-i}$ with $o_i(S'_0, S_N, (\theta_i, \hat\theta_{-i}))$ $= o_i(S_0, S_N, (\theta_i, \hat\theta'_{-i}))$. So $S''_0$ is safe relative to $(S_0, S_N)$. The second claim follows because a best response over a set stays a best response over a subset that contains it.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.3, Observation 2 (p. 435).
