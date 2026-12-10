# Depth of the optimal powers-of-three strategy

This page gives the number of pooled stages for a nested pooling strategy at prevalence $p$ that splits every positive pool into three equal parts, so that all pool sizes are powers of three.

**Setting.** Individuals are infected independently with prevalence $p \in (0,1)$; write $q = 1-p$. A pooled test on a set of individuals is negative iff all of them are uninfected. A *nested strategy* $(k, \mathbf{m})$ with $\mathbf{m} = (m_1,\ldots,m_k)$, $m_1 > \cdots > m_k$ and each $m_{j+1}$ dividing $m_j$, tests a pool of $m_1$ individuals; if positive, it tests its $m_1/m_2$ sub-pools of size $m_2$; every positive pool of size $m_j$ is split into $m_j/m_{j+1}$ pools of size $m_{j+1}$; finally every member of a positive pool of size $m_k$ is tested individually ($k=0$ means individual testing, cost $1$). The number $k$ of pooled stages is the *depth*.

The *cost* $D_k(\mathbf{m},p)$ of $(k,\mathbf{m})$ is its expected number of tests per individual. For $k \ge 1$ it is $D_k(\mathbf{m},p) = 1 + \sum_{i=1}^{k}\big(\frac{1}{m_i} - \frac{q^{m_i}}{m_{i+1}}\big)$ with $m_{k+1} := 1$. The *multipliers* of $(k,\mathbf{m})$ are $\pi = (m_k, m_{k-1}/m_k, \ldots, m_1/m_2)$. For $p \le 1-3^{-1/3}$, some optimal strategy has multipliers of the form $(2\text{ or }3,\ 3, \ldots, 3,\ 3\text{ or }4)$ for a suitable depth $k = k(p)$ ([Optimal nested strategies use ratios of three](optimal-nested-strategies-use-ratios-of-three.md)). The form $(3,\ldots,3)$ is $\mathbf{m} = (3^k,\ldots,9,3)$. Here $\log_3$ is the base-$3$ logarithm and $\lfloor x \rfloor$ is the integer part of $x$.

**Theorem.** Let $p \le 1 - 3^{-1/3}$. Among these multiplier forms, for $(3,\ldots,3)$ the depth is $k_3(p) = \lfloor \log_3(1/|\log_3 q|)\rfloor$.

## Sources

- Inés Armendáriz, Pablo A. Ferrari, Daniel Fraiman, José M. Martínez and Silvina Ponce Dawson, "Group Testing With Nested Pools", IEEE Transactions on Information Theory 68 (2022), 1119–1132, <https://doi.org/10.1109/tit.2021.3123929>; numbering as in arXiv:2005.13650: Proposition 3.2, the depth formula (3.31).
