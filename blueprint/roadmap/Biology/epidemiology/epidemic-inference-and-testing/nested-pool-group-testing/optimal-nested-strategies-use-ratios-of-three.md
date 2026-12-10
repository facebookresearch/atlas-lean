# Optimal nested strategies use ratios of three

This page asks which nested pooling strategies minimise the expected number of tests per individual at a given prevalence. It also asks for which prevalences pooling does better than testing every individual separately.

**Setting.** Individuals are infected independently with prevalence $p \in (0,1)$; write $q = 1-p$. A pooled test on a set of individuals is negative iff all of them are uninfected. A *nested strategy* $(k, \mathbf{m})$ with $\mathbf{m} = (m_1,\ldots,m_k)$, $m_1 > \cdots > m_k$ and each $m_{j+1}$ dividing $m_j$, tests a pool of $m_1$ individuals; if positive, it tests its $m_1/m_2$ sub-pools of size $m_2$; every positive pool of size $m_j$ is split into $m_j/m_{j+1}$ pools of size $m_{j+1}$; finally every member of a positive pool of size $m_k$ is tested individually ($k=0$ means individual testing, cost $1$).

The *cost* $D_k(\mathbf{m},p)$ of $(k,\mathbf{m})$ is its expected number of tests per individual. For $k \ge 1$ it is $D_k(\mathbf{m},p) = 1 + \sum_{i=1}^{k}\big(\frac{1}{m_i} - \frac{q^{m_i}}{m_{i+1}}\big)$ with $m_{k+1} := 1$, and $D_0 = 1$. A strategy is *optimal* for $p$ if no nested strategy has a smaller cost. The *multipliers* of $(k,\mathbf{m})$ are the ratios of successive pool sizes, read from the last pool up: $\pi = (m_k, m_{k-1}/m_k, \ldots, m_1/m_2)$.

**Theorem.** If $p \ge 1 - 3^{-1/3}$, individual testing is optimal. If $p \le 1 - 3^{-1/3}$, some optimal strategy has multipliers $\pi = (m_k, m_{k-1}/m_k, \ldots, m_1/m_2)$ of the form

$$\pi = (2\text{ or }3,\ 3, \ldots, 3,\ 3\text{ or }4),$$

that is $\mathbf{m}$ is one of $(3^k,\ldots,9,3)$, $(4\cdot 3^{k-1}, 3^{k-1},\ldots,3)$, $(2\cdot 3^{k-1},\ldots,6,2)$ or $(8\cdot 3^{k-2}, 2\cdot 3^{k-2},\ldots,6,2)$ for a suitable depth $k = k(p)$.

## Expansion

Optimality is proved by a sequence of local exchange lemmas on the multipliers showing that an optimal strategy can only use the multipliers listed. Heuristically, each stage trades a factor-$\pi$ split against one extra test, and the integer maximizing $\pi^{1/\pi}$ is $3$ (the same reason $3$ is the most economical radix).

## Sources

- Inés Armendáriz, Pablo A. Ferrari, Daniel Fraiman, José M. Martínez and Silvina Ponce Dawson, "Group Testing With Nested Pools", IEEE Transactions on Information Theory 68 (2022), 1119–1132, <https://doi.org/10.1109/tit.2021.3123929>; numbering as in arXiv:2005.13650: Theorem 3.1 and Proposition 3.1.
