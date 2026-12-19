# Poisson construction of the Λ-coalescent

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$, and let $(p_i, t_i)_{i \ge 1}$ be the points of a Poisson point process on $(0, 1] \times \mathbb{R}_+$ with intensity $p^{-2}\Lambda(dp) \otimes dt$. At each time $t_i$ perform a $p_i$-merger: every block present takes part independently with probability $p_i$, and the blocks that take part merge into one. Restricted to $\{1, \dots, n\}$ this is well defined, because only finitely many points change the restriction in a bounded time interval (two given integers merge at total rate $\int p^2 \cdot p^{-2}\Lambda(dp) = \Lambda([0, 1]) < \infty$); the restrictions are consistent, and the resulting process on partitions of $\mathbb{N}$ is the [$\Lambda$-coalescent](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md), whose $b$-block, $k$-merger rate is $\lambda_{b,k} = \int_0^1 p^{k-2}(1 - p)^{b-k}\Lambda(dp)$ (Berestycki 2009, Theorem 3.2 and Sec. 3.1). The target is this construction and its equality in law with the coalescent defined by the [merger-rate generator](the-coalescent-rate-matrix-on-partitions-of-a-fi.md).

## Depends on

- [Pitman's merger rate](merger-rate.md)
- [Pitman's consistency relation](merger-rate-consistent.md)
- [The p-merger of a partition](p-merger.md)
- [Finite effective activity of Poisson mergers](poisson-mergers-finite-effective-activity.md)
- [Rate of a specified Poisson merger](poisson-mergers-specified-block-rate.md)
- [Consistent Poisson construction on the natural numbers](poisson-construction-consistent-restrictions.md)
- [The Poisson construction has the generator-defined Λ-coalescent law](poisson-construction-generator-law.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [The Λ-coalescent on the natural numbers](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Proof depends on

- [Pitman's consistency relation](merger-rate-consistent.md)
- [Finite effective activity of Poisson mergers](poisson-mergers-finite-effective-activity.md)
- [Rate of a specified Poisson merger](poisson-mergers-specified-block-rate.md)
- [Consistent Poisson construction on the natural numbers](poisson-construction-consistent-restrictions.md)
- [The Poisson construction has the generator-defined Λ-coalescent law](poisson-construction-generator-law.md)

## Expansion

1. State the Kingman component as a separate result after resolving the measure domain in the corollary before Berestycki's Theorem 3.3. The corollary begins: “Let $\Lambda$ be a measure on (0,1) and let $\rho:= \Lambda(\{0\})$.” This does not specify a measure with positive mass at zero, whereas the following paragraph describes an atom at zero adding a Kingman component. Locate the definition of $\hat\Lambda$ referenced by the corollary's decomposition equation before introducing it in a statement. Reuse [Kingman's coalescent](merger-rate-dirac-zero.md) for the existing Kingman-rate result.
2. Locate a settled statement of the independence required when adding pair mergers to the Poisson mergers. The paragraph and corollary before Theorem 3.3 state that every pair of blocks merges at rate $\rho$, but do not explicitly state independence from the Poisson point process or between pair-merger mechanisms.

## Sources

- Original result: J. Pitman, Coalescents with multiple collisions, Ann. Probab. 27 (1999), 1870–1902. <https://doi.org/10.1214/aop/1022874819> The construction follows Berestycki (2009), Theorem 3.2.
- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009. <https://arxiv.org/abs/0909.3985>
