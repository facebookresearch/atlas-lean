# Holding times and jump chain of Kingman's n-coalescent are independent

Let $n \ge 2$ and let $X^n$ be Kingman's $n$-coalescent, the
[continuous-time Markov chain path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with
[Kingman's partition rate matrix](partition-rate.md) started from the partition of $\{1, \dots, n\}$ into singletons. Let
$\Sigma_n, \Sigma_{n-1}, \dots, \Sigma_1$ be the successive partitions it visits ($\Sigma_k$ has $k$ blocks) and
$T_k$ the time it spends in $\Sigma_k$, $2 \le k \le n$. Then $T_n, \dots, T_2$ are independent,
$T_k \sim \mathrm{Exp}\binom k2$, and $(T_k)_{2 \le k \le n}$ is independent of $(\Sigma_k)_{1 \le k \le n}$, whose
transition from a partition with $k$ blocks chooses each pair of blocks with probability $1/\binom k2$ and merges it. Its marginal at $\Sigma_k$ is the [jump-chain law after $n-k$ jumps](jump-law.md), given by [Kingman's formula](jump-law-eq.md). In particular $(T_k)$ is a
[family of Kingman holding times](../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md), so the time to the most recent common ancestor of the
sample, $\sum_{k=2}^n T_k$, has [expectation $2(1 - 1/n)$](../kingman-s-coalescent-and-watterson-s-estimator/integral-tmrca.md).

## Depends on

- [Kingman's partition rate matrix](partition-rate.md)
- [Path process of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the jump chain of Kingman's coalescent](jump-law.md)
- [Kingman holding times](../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Validity of Kingman's partition rate matrix](is-rate-matrix-partition-rate.md)
- [Jump chain of the path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-chain.md)
- [Kingman's jump matrix](jump-matrix.md)

## Proof depends on

- [Holding times of the path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Kingman's formula for the jump chain](jump-law-eq.md)
- [Law of the step sequence](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md): independent step maps and exponential clocks in the actual path construction.
- [Expected time to the most recent common ancestor](../kingman-s-coalescent-and-watterson-s-estimator/integral-tmrca.md): the stated finite-sample expectation.
- [Jump matrix of a rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Product law of the jump map and clock in one step](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Path value between consecutive jump times](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Joint independence from independence within and across steps](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-uncurry.md)
- [Independence of disjoint groups of independent σ-algebras](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Measurable functions of independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Distribution function of an exponential clock](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Scaling a gamma random variable](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-scaling/gamma-measure-map-const-mul.md): the shape-one case for exponential clocks.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, lecture notes (2009), [arXiv:0909.3985v1](https://arxiv.org/abs/0909.3985v1), §2.1.1, pp. 32–33 (initial partition and merger rates); §2.1.3, second proof of Theorem 2.2, pp. 37–38 (exponential holding times and their independence from the sequence of visited partitions), and Corollary 2.3, equation (27), p. 40 (law at $k$ blocks).
- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4>, Section 2, Theorem 1 (independence of the death process and the jump chain, and the transition and absolute probabilities (2.2)–(2.3) of the jump chain).
- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 7.2 (the $i$-coalescent spends an exponential time with mean $2/(l(l - 1))$ in its state with $l$ classes, independently of the jump chain).
