# Ancestral partitions of Cannings models converge to the Λ-coalescent in Skorokhod space

Let $\Lambda$ be a measure on $[0, 1]$, and for each population size $N$ let a [Cannings model](../cannings-models/cannings-model.md) be given such that the [Möhle–Sagitov conditions](mohle-sagitov-lambda.md) for $\Lambda$ hold. Let $c_N$ be the [probability](../cannings-models/coal-prob.md) that two sampled children share a parent. Fix a sample size $n \ge 1$. For $N \ge n$ with $c_N > 0$ let $A^{(N)}_g$ be the ancestral partition of the sample $g$ generations back, started from the partition into singletons, where the generations are independent, and let $\Pi_N$ be its one-generation transition matrix on the set $\mathcal P_n$ of partitions of the sample.

1. We have $c_N^{-1} (\Pi_N - I) \to Q^\Lambda_n$ entrywise, where $Q^\Lambda_n$ is the [rate matrix of the Λ-coalescent](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md) on $\mathcal P_n$. In the limit exactly one group of $k \ge 2$ of the $b$ present blocks merges at a time, with the rate $\lambda_{b,k} = \int_{[0,1]} x^{k-2} (1 - x)^{b-k} \, \Lambda(dx)$.
2. The processes $X^{(N)}_t = A^{(N)}_{\lfloor t / c_N \rfloor}$, $t \ge 0$, converge in law in $D([0, \infty), \mathcal P_n)$ with the local $J_1$ topology to the Λ-coalescent on the sample, that is, the continuous-time Markov chain with the rate matrix $Q^\Lambda_n$ that starts from singletons.

For $\Lambda = \delta_0$ this is the convergence to [Kingman's coalescent](../kingman-limit-of-cannings-models/path-level-convergence-of-rescaled-ancestral-par.md).

## Depends on

- [Cannings model of a haploid population](../cannings-models/cannings-model.md)
- [Coalescence probability of a Cannings model](../cannings-models/coal-prob.md)
- [Möhle–Sagitov conditions for a Λ-coalescent limit](mohle-sagitov-lambda.md)
- [One-generation transition matrix of the ancestral partition](../kingman-limit-of-cannings-models/ancestral-matrix.md)
- [Pitman's merger rate](../../coalescents/merger-rate.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Probability that k sampled lineages share a parent](../cannings-models/merge-prob.md)
- [Probability of a simultaneous double merger](../cannings-models/double-merge-prob.md)
- [One-generation sampling identity for Cannings partitions](../cannings-models/exact-one-generation-sampling-identity-for-canni.md)
- [Generator convergence of Cannings ancestral partition chains under pattern limits](generator-convergence-of-cannings-partition-chai.md)
- [Markov chains on a finite set with converging generators converge in Skorokhod space](../../../../Probability/convergence-of-measures/skorokhod-space/chains-with-converging-generators-converge-in-skorokhod-space.md)

## Expansion

First compare the statement with the convergence theorem in M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761>, Theorem 2.1 (not read; unverified), the place given on the page on the [Möhle–Sagitov limit of the lineage count](tendsto-lineage-matrix-pow.md), and with S. Sagitov, The general coalescent with asynchronous mergers of ancestral lines, *J. Appl. Probab.* 36 (1999), 1116–1125 (not read; unverified), where the place is to be found.

A good expansion obtains the limits of the probabilities of all merger patterns in one generation by inclusion and exclusion from the probabilities that $k$ children share a parent, and applies the general theorem on chains with converging generators.

## Related topics

- [Convergence of Cannings ancestral partition chains for a fixed sample size](mohle-sagitov-fixed-n-cannings-partition-generat.md): the finite-dimensional distributions, under limits for all merger patterns
- [Möhle–Sagitov limit of the lineage count of Cannings models](tendsto-lineage-matrix-pow.md): the number of blocks

## Sources

Convergence results of this kind are known, see the works named under Expansion. The form given here and its proof are derived here.
