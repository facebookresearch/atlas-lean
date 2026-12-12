# Entry at the edges of the network

Under the hypotheses of [entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md), let $\Lambda$ be the matrix with entries

$$\Lambda_{ki} = \partial\log(\tilde\beta_k\tilde\alpha_k)/\partial\log M_i,$$

the partial-equilibrium elasticity of industry $k$'s sales share with respect to entry in industry $i$, assuming all centralities are positive.

**Theorem.**

1. If industry $i$ buys from no industry ($\omega_{ij} = 0$ for all $j$), then $\partial\tilde\beta_k/\partial\log M_i = 0$ for every $k$.
2. If industry $i$ sells to no industry ($\omega_{ji} = 0$ for all $j$), then $\partial\tilde\alpha_k/\partial\log M_i = 0$ for every $k \ne i$.
3. If industry $k$ is isolated, trading with no other industry ($\omega_{kj} = \omega_{jk} = 0$ for all $j \ne k$), then $\Lambda_{ki} = \Lambda_{ik} = 0$ for all $i \ne k$.

In particular, in a chain where each industry $k$ sells to industry $k - 1$ and to the household, entry in the most upstream industry $N$ leaves every supplier centrality unchanged, and entry in the most downstream industry $1$ leaves every other consumer centrality unchanged.

**Proof.** Write $K = S\Omega$ and $L = D\Omega$, so that $\Psi^s = \sum_n K^n$ and $(I - L)^{-1} = \sum_n L^n$, whenever the series converge (as for the inverses assumed to exist).

1. Row $i$ of $\Omega$, and hence of $K$, is zero, so row $i$ of every $K^n$ with $n \ge 1$ is zero, and $\Psi^s_{ik} = \mathbf 1(i = k)$. Entry shifts supplier and consumer centrality then gives $\partial\tilde\beta_k/\partial\log M_i = 0$.
2. Column $i$ of $\Omega$, and hence of $L$, is zero, so column $i$ of every $L^n$ with $n \ge 1$ is zero, and $[(I - L)^{-1}]_{ki} = 0$ for $k \ne i$. So $\Psi^d_{ki} = 0$ and $\partial\tilde\alpha_k/\partial\log M_i = 0$.
3. If $k$ is isolated, the only walks through $k$ stay at $k$. So $\Psi^s_{ik} = \Psi^s_{ki} = 0$ and $[(I - L)^{-1}]_{ki} = [(I - L)^{-1}]_{ik} = 0$ for $i \ne k$. By entry shifts supplier and consumer centrality, the derivatives of $\tilde\beta_k, \tilde\alpha_k$ in $\log M_i$, and of $\tilde\beta_i, \tilde\alpha_i$ in $\log M_k$, all vanish. ∎

## Depends on

- [Entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md)

## Proof depends on

- [Entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md)

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.4.3 (path example, Figure 5) and Section 5.4.4, the definition of $\Lambda$ and the isolated-industry remark. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 24–25.
