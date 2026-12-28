# The Poisson construction on a finite sample is the Λ-coalescent of that sample

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$ and let $n \ge 1$. The [Poisson construction](poisson-construction-on-a-finite-sample.md) $\Pi^n$ on $\{1, \dots, n\}$ has the finite-dimensional distributions of the [path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with the [Λ-coalescent rate matrix](the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$ started from the partition into singletons. In particular, while $\Pi^n$ has $b$ blocks, a given set of $k \ge 2$ of them merges into one block, and no other block joins them, at rate

$$
\int_{(0, 1]} p^{k} (1 - p)^{b - k}\, p^{-2}\, \Lambda(dp) = \lambda_{b,k},
$$

[Pitman's merger rate](merger-rate.md) for $2 \le k \le b$.

## Depends on

- [Poisson construction of the Λ-coalescent on a finite sample](poisson-construction-on-a-finite-sample.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Pitman's merger rate](merger-rate.md)

## Proof depends on

- [Finitely many mergers in bounded time in the Poisson construction](finitely-many-poisson-mergers-in-bounded-time.md)
- [Poisson construction of finite Markov chains by random maps](../../../Probability/markov-chains/finite-continuous-time-markov-chains/poisson-maps-for-finite-markov-chains.md)
- [Mapping theorem](../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Intersecting a Bernoulli random subset with a fixed set](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/map-inter-set-bernoulli.md)
- [Pitman's integral formula for merger rates when $2 \le k \le b$](merger-rate-of-le.md)
- [The finite-dimensional distributions of the path process](lambda-fdd-eq-input-measure-real.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3: the merger rates of a process performing $p$-mergers at rate $\nu(dp)$ and their form (59) for $\nu(dp) = p^{-2}\Lambda(dp)$ (p. 69), and Theorem 3.2 with the paragraph after it (p. 70).
