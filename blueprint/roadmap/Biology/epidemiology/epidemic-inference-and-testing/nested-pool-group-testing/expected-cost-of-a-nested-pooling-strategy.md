# Expected cost of a nested pooling strategy

This page computes the expected number of laboratory tests per individual used by a nested pooling strategy. Such a strategy splits each positive pool into equal sub-pools over several stages and then tests the members of the last positive pools individually.

**Setting.** Individuals are infected independently with prevalence $p \in (0,1)$; write $q = 1-p$. A pooled test on a set of individuals is negative iff all of them are uninfected. A *nested strategy* $(k, \mathbf{m})$ with $\mathbf{m} = (m_1,\ldots,m_k)$, $m_1 > \cdots > m_k$ and each $m_{j+1}$ dividing $m_j$, tests a pool of $m_1$ individuals; if positive, it tests its $m_1/m_2$ sub-pools of size $m_2$; every positive pool of size $m_j$ is split into $m_j/m_{j+1}$ pools of size $m_{j+1}$; finally every member of a positive pool of size $m_k$ is tested individually ($k=0$ means individual testing, cost $1$).

**Proposition.** For a nested strategy $(k,\mathbf{m})$ with $k \ge 1$, the expected number of tests per individual $D_k(\mathbf{m},p)$ is

$$D_k(\mathbf{m},p) = \frac{1}{m_1} + 1 - q^{m_k} + \sum_{j=2}^{k}\frac{1}{m_j}\big(1 - q^{m_{j-1}}\big) = 1 + \sum_{i=1}^{k}\Big(\frac{1}{m_i} - \frac{q^{m_i}}{m_{i+1}}\Big)\quad(m_{k+1} := 1).$$

## Expansion

The cost formula follows because a pool of size $m_j$ ($j \ge 2$) is tested only if its parent pool of size $m_{j-1}$ is positive, and $(1-Y_{\text{parent}})(1-Y_{\text{child}}) = 1-Y_{\text{child}}$, where $Y$ is $1$ if the pool tests negative and $0$ otherwise.

## Sources

- Inés Armendáriz, Pablo A. Ferrari, Daniel Fraiman, José M. Martínez and Silvina Ponce Dawson, "Group Testing With Nested Pools", IEEE Transactions on Information Theory 68 (2022), 1119–1132, <https://doi.org/10.1109/tit.2021.3123929>; numbering as in arXiv:2005.13650: Proposition 2.1.
