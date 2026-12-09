# Le Cam's first lemma (general contiguity characterization)

For sequences of probability measures $(P_n)$ and $(Q_n)$ on $(\Omega_n, \mathcal{F}_n)$, $(Q_n)$ is contiguous with respect to $(P_n)$ if and only if every weak cluster point $V$ of $dQ_n/dP_n$ under $P_n$ satisfies $\mathbb{E}[V] = 1$, equivalently every weak cluster point $U$ of $dP_n/dQ_n$ under $Q_n$ satisfies $\mathbb{P}(U > 0) = 1$.

Let $(\Omega_n, \mathcal{F}_n)$ be measurable spaces and let $P_n, Q_n$ be probability measures on $(\Omega_n, \mathcal{F}_n)$ for each $n \ge 1$. Write $dQ_n/dP_n : \Omega_n \to [0, \infty)$ for the Radon–Nikodym derivative of the $P_n$-absolutely continuous part in the Lebesgue decomposition of $Q_n$ with respect to $P_n$, and symmetrically $dP_n/dQ_n$ for the $Q_n$-absolutely continuous part of $P_n$. Then the following four statements are equivalent:

1. $Q_n \lhd P_n$ (contiguity: $P_n(A_n) \to 0 \implies Q_n(A_n) \to 0$ for every sequence $A_n \in \mathcal{F}_n$).
2. Whenever $dP_n/dQ_n$ converges in distribution along a subsequence under $Q_n$ to a $[0, \infty)$-valued random variable $U$, $\mathbb{P}(U > 0) = 1$.
3. Whenever $dQ_n/dP_n$ converges in distribution along a subsequence under $P_n$ to a $[0, \infty)$-valued random variable $V$, $\mathbb{E}[V] = 1$.
4. For every sequence of measurable real random variables $T_n : \Omega_n \to \mathbb{R}$, $T_n \to 0$ in $P_n$-probability implies $T_n \to 0$ in $Q_n$-probability.

In particular, when $dQ_n/dP_n \xrightarrow{d} V$ under $P_n$ along the full sequence, $Q_n \lhd P_n$ holds if and only if $\mathbb{E}[V] = 1$ (which holds for $V = e^{\Lambda}$ with $\Lambda \sim N(-\sigma^2/2, \sigma^2)$).

## Background

- [Le Cam's first lemma](../../contiguity-and-le-cam-s-lemmas/is-contiguous-with-density-exp.md): the locally asymptotically normal specialization with log-likelihood ratio converging to $N(-\sigma^2/2, \sigma^2)$.

## Expansion

Statement prerequisites:

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

Proof prerequisites:

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Contiguity transfers convergence in probability](../../contiguity-and-le-cam-s-lemmas/tendsto-measure-abs-sub-ge.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- L. Le Cam, "Locally asymptotically normal families of distributions", *University of California Publications in Statistics* 3 (1960), 37–98.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 6.4, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Theorem 12.3.1, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
