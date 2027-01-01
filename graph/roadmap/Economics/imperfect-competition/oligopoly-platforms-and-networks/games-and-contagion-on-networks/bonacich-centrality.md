# Bonacich centrality

Bonacich centrality scores each node of a network by the sum of the weight products of the walks that start at it, with walks of length $k$ discounted by the factor $\lambda^k$; the scores of all nodes are finite exactly when the discount is below the inverse spectral radius.

**Setting.** Let $G=(g_{ij})$ be an $n\times n$ matrix with nonnegative entries and spectral radius $\rho(G)$. Let $\mathbf 1\in\mathbb R^n$ be the all-ones vector and fix $\lambda\ge 0$ with $\lambda\rho(G)<1$ (any $\lambda\ge 0$ is allowed when $\rho(G)=0$).

**Definition (Bonacich centrality).** The matrix $I-\lambda G$ is invertible and

$$
M(G,\lambda)=(I-\lambda G)^{-1}=\sum_{k=0}^{\infty}\lambda^k G^k ,
$$

where the Neumann series converges because $\lambda\rho(G)<1$. The Bonacich centrality vector is

$$
b(G,\lambda)=M(G,\lambda)\mathbf 1,\qquad b_i(G,\lambda)=\sum_{k=0}^{\infty}\lambda^k\sum_{j=1}^{n}(G^k)_{ij}.
$$

For a weight vector $w\in\mathbb R^n$ the weighted variant is $b_w(G,\lambda)=M(G,\lambda)w$.

**Remarks.** For a $0$–$1$ matrix, $(G^k)_{ij}$ counts walks of length $k$ from $i$ to $j$, so $b_i$ counts all walks from $i$ with discount $\lambda^k$. Every entry of $M$ is nonnegative, $m_{ii}\ge 1$, and $b_i\ge 1$ for all $i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bonacich, P. (1987). Power and centrality: a family of measures. American Journal of Sociology 92(5), 1170–1182. [doi:10.1086/228631](https://doi.org/10.1086/228631)
- Ballester, C., Calvó-Armengol, A. and Zenou, Y. (2006). Who's who in networks. Wanted: the key player. Econometrica 74(5), 1403–1417. [doi:10.1111/j.1468-0262.2006.00709.x](https://doi.org/10.1111/j.1468-0262.2006.00709.x) (use of the measure as an equilibrium characterisation)
