# Total exit rate of a finite Λ-coalescent

Let $\Lambda$ be a finite nonnegative Borel measure on $[0,1]$ and $n\ge 1$ an integer. Consider the chain on partitions of $\{1,\dots,n\}$ with Λ-coalescent rate matrix $Q_n^\Lambda$. For a partition with $b$ blocks, let $q_b$ be the sum of the rates to all other partitions. Then $q_1=0$, and for every integer $2\le b\le n$,

$$
q_b=\sum_{k=2}^{b}\binom{b}{k}\lambda_{b,k}=\int_{[0,1]}\frac{1-(1-x)^b-bx(1-x)^{b-1}}{x^2}\,\Lambda(dx).
$$

Here $\lambda_{b,k}$ is the rate in $Q_n^\Lambda$ for merging a specified set of $k$ of the $b$ blocks, and the integrand at $x=0$ is defined by continuity as $\binom{b}{2}$.

## Depends on

- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)

## Proof depends on

None.

## Sources

- J. Pitman, "Coalescents with multiple collisions", Annals of Probability 27 (1999), 1870–1902, doi:10.1214/aop/1022874819, Section 2.1, equations (5)–(6), pp. 1873–1874.
