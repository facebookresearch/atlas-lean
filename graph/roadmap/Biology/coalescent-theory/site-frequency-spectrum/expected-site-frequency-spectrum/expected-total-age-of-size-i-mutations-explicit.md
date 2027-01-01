# Expected total age of mutations of a given size in Kingman's coalescent

Take Kingman's coalescent on $n \ge 2$ leaves. Let $T_k$ be the time it has $k$ lineages, $V_{k+1} = \sum_{j > k} T_j$ the time at which that period starts, and $c_k = \binom{k}{2}$. Mutations fall on the branches as a Poisson process of intensity $\theta/2$ per unit length, under the infinite-sites model, independently of the topology and the holding times. A mutation is of size $i$ if it is carried by exactly $i$ leaves, $1 \le i \le n - 1$, and its age is its distance from the present.

A mutation on one of the $k$ branches of period $k$ falls at time $V_{k+1} + U T_k$ with $U$ uniform on $[0, 1]$. That branch subtends exactly $i$ leaves with probability $\binom{n-i-1}{k-2} \big/ \binom{n-1}{k-1}$. Hence the expected sum of the ages of the size-$i$ mutations is

$$\mathbb{E}\Bigl[\sum_{\text{size-}i\text{ mutations}} \text{age}\Bigr] = \frac{\theta}{2} \sum_{k=2}^{n-i+1} k\, \frac{\binom{n-i-1}{k-2}}{\binom{n-1}{k-1}} \Bigl(\frac{1}{c_k} \sum_{j=k+1}^{n} \frac{1}{c_j} + \frac{1}{c_k^2}\Bigr).$$

Dividing by the [expected number of size-$i$ mutations](integral-sfs.md), $\mathbb{E}\,\xi_i = \theta / i$, gives the mean age of a size-$i$ mutation in the sense of Campbell's formula. The same weights without the age factor give $\theta / i$.

## Depends on

- [Rate matrix of Kingman's partition-valued coalescent](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Holding times of Kingman's coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)
- [Definition of a site-frequency count from branch mutations](../covariances-of-the-site-frequency-spectrum/sfs-count-as-branch-sum.md)
- [The law of a uniform random variable](../../../../Probability/distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)
- [Expected site frequency spectrum](integral-sfs.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Restriction theorem](../../../../Probability/point-processes/poisson-point-processes/map-restrict-pi.md)
- [Mapping theorem](../../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Campbell's formula](../../../../Probability/point-processes/poisson-point-processes/lintegral-lintegral.md)
- [Integral of Icc](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/moments-of-a-uniform-law-on-a-real-interval/integral-of-icc.md)
- [Holding times and jump chain of Kingman's n-coalescent are independent](../../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Random-joining law on block-size lists](random-joining.md)
- [Expected number of blocks of size $i$](join-step-iterate-count.md)
- [Expected coalescent holding time](../../kingman-s-coalescent-and-watterson-s-estimator/integral-t.md)
- [Second moments of the holding times](../../kingman-s-coalescent-and-watterson-s-estimator/integral-t-mul-t.md)
- [Measurable functions of disjoint blocks preserve mutual independence](../../../../Probability/foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md)
- [The integral of a product of independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Expected block counts weighted by coalescence times sum to $2/i$](sum-block-count-mul-inv-choose-two.md)

## Sources

- R. C. Griffiths and S. Tavaré, The age of a mutation in a general coalescent tree, *Comm. Statist. Stochastic Models* 14 (1998), 273–295 (age of a mutation; motivation).
- Y.-X. Fu, Statistical properties of segregating sites, *Theor. Popul. Biol.* 48 (1995), 172–197 (branch classes).
