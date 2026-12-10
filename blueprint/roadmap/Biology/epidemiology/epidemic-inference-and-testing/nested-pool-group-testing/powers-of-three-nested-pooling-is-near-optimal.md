# Powers-of-three nested pooling is near optimal

This page compares the expected cost of the nested pooling strategy that splits every positive pool into three with the cost of the best nested strategy. It asks how both costs behave as the prevalence $p$ becomes small.

**Setting.** Individuals are infected independently with prevalence $p \in (0,1)$; write $q = 1-p$. A pooled test on a set of individuals is negative iff all of them are uninfected. A *nested strategy* $(k, \mathbf{m})$ with $\mathbf{m} = (m_1,\ldots,m_k)$, $m_1 > \cdots > m_k$ and each $m_{j+1}$ dividing $m_j$, tests a pool of $m_1$ individuals; if positive, it tests its $m_1/m_2$ sub-pools of size $m_2$; every positive pool of size $m_j$ is split into $m_j/m_{j+1}$ pools of size $m_{j+1}$; finally every member of a positive pool of size $m_k$ is tested individually ($k=0$ means individual testing, cost $1$).

The *cost* $D_k(\mathbf{m},p)$ of $(k,\mathbf{m})$ is its expected number of tests per individual. For $k \ge 1$ it is $D_k(\mathbf{m},p) = 1 + \sum_{i=1}^{k}\big(\frac{1}{m_i} - \frac{q^{m_i}}{m_{i+1}}\big)$ with $m_{k+1} := 1$, and $D_0 = 1$. The *optimal cost* $D_{\mathrm{opt}}(p)$ is the minimum of $D_k(\mathbf{m},p)$ over all nested strategies. The *powers-of-three strategy* of depth $k$ is $\mathbf{m}_{33} = (3^k,\ldots,9,3)$, and its depth is taken to be $k_3(p) = \lfloor \log_3(1/|\log_3 q|)\rfloor$, where $\log_3$ is the base-$3$ logarithm. Here $\log$ is the natural logarithm, $e$ is Euler's number, and $O(\cdot)$ is taken as $p \to 0$.

**Theorem.** For $p \le 1 - 3^{-1/3}$, the powers-of-three strategy satisfies $D_{k_3}(\mathbf{m}_{33}, p) \le \frac{3}{\log 3}\, p\log(1/p) + 6p$, the optimal cost is $D_{\mathrm{opt}}(p) = O(p\log(1/p))$, and

$$\big|D_{k_3}(\mathbf{m}_{33},p) - D_{\mathrm{opt}}(p)\big| \le \Big(\frac{3}{\log 3} - e\Big)p\log(1/p) + 12p + 4p^2\log(1/p),$$

where $\frac{3}{\log 3} - e \approx 0.013$.

## Expansion

Summing the per-stage costs of the powers-of-three strategy gives the leading term $\frac{3}{\log 3}\,p\log(1/p)$. The comparison bound shows that no nested strategy improves the constant by more than $\frac{3}{\log 3} - e$.

## Sources

- Inés Armendáriz, Pablo A. Ferrari, Daniel Fraiman, José M. Martínez and Silvina Ponce Dawson, "Group Testing With Nested Pools", IEEE Transactions on Information Theory 68 (2022), 1119–1132, <https://doi.org/10.1109/tit.2021.3123929>; numbering as in arXiv:2005.13650: Theorem 5.1.
