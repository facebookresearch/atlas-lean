# Left-tail centrality in a complementary economy

Take the [nested CES production network economy](nested-ces-production-network-economy.md) with $\sigma_k < 1$ for every $k$. For units $i$ and $j$, let $d(j, i)$ be the length of the shortest downstream path from $i$ to $j$: the least $n \ge 1$ for which there are units $i = k_0, \dots, k_n = j$ with $A_{k_m, k_{m-1}} > 0$ for each $m$, with $d(i, i) = 0$ and $\alpha^{d(j, i)} = 0$ when there is no such path. Here $\alpha^0 = 1$. Let $\gamma^L_i$ be the left-tail centrality of [left-tail and right-tail centrality](tail-centralities.md).

**Theorem.** If $0 < A_{i,i} < 1$, then

$$\gamma^L_i = \frac{1}{1 - \alpha} \sum_{j=1}^N \beta_j \alpha^{d(j, i)}.$$

**Proof.** With $\theta = -e_i$ and every $\sigma_k < 1$, the recursion of [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) reads

$$\varphi_k = [k = i] + \alpha\max_{l \in S_k}\varphi_l \qquad (k = 1, \dots, N),$$

where $[k = i]$ is $1$ if $k = i$ and $0$ otherwise.

Put $\psi_k = \alpha^{d(k, i)}/(1 - \alpha)$. Since $0 \le \alpha < 1$, $x \mapsto \alpha^x$ is nonincreasing on $\{0, 1, 2, \dots\}$, so a maximum of the $\psi_l$ is attained at a least $d(l, i)$. Check that $\psi$ solves the recursion.

- For $k = i$: $A_{i,i} > 0$ gives $i \in S_i$, and $\psi_l \le \psi_i$ for all $l$, so the right side is $1 + \alpha/(1 - \alpha) = 1/(1 - \alpha) = \psi_i$.
- For $k \ne i$ downstream of $i$: a shortest path to $k$ ends with a step from some $l \in S_k$, so $d(k, i) = 1 + \min_{l \in S_k} d(l, i)$, where the minimum is over the $l$ with a path from $i$ or equal to $i$. The right side is $\alpha\cdot\alpha^{d(k, i) - 1}/(1 - \alpha) = \psi_k$.
- For $k \ne i$ not downstream of $i$: no $l \in S_k$ is $i$ or downstream of $i$, so every $\psi_l$ with $l \in S_k$ is $0$, and the right side is $0 = \psi_k$.

By uniqueness in [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md), $\varphi(-e_i) = \psi$. By [tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md),

$$\gamma^L_i = -\lambda(-e_i) = \beta^{\top}\varphi(-e_i) = \frac{1}{1 - \alpha}\sum_j \beta_j\alpha^{d(j, i)}.$$

∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [Left-tail and right-tail centrality](tail-centralities.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)
- [Tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 5.1, the definition of a complementary economy, Proposition 3, equation (16), and footnote 16. Locators are to the published article: page 2100.
