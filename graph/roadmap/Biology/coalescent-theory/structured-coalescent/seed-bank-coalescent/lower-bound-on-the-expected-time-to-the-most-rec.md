# Lower bound on the expected time to the most recent common ancestor of the seed-bank coalescent

Let $c, K \in (0, \infty)$ and, for the [seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md) with seed-bank intensity $c$
and relative seed-bank size $1/K$, let $T_{\mathrm{MRCA}}[n]$ be the first time at which its
block-counting process, started from $n$ active and no dormant blocks, has one block left. Then

$$\liminf_{n \to \infty} \frac{\mathbb E\, T_{\mathrm{MRCA}}[n]}{\log \log n} > 0 .$$

## Depends on

- [Seed-bank coalescent: active/dormant lineages](seed-bank-coalescent-active-dormant-lineages.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
- [Coupling inequalities and monotonicity of the coloured seed-bank coalescent](coloured-seed-bank-coalescent-dominance.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Competing exponential clocks](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [The memoryless property characterizes the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Expectation of a sum of indicators](../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)
- [Variance of a sum of pairwise independent indicators is at most its mean](../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/variance-partial-sum-indicators-le.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Expected maximum of independent exponential random variables](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/integral-i-sup-of-has-law-exp-measure.md)
- [Explicit harmonic error bound at integers](../../../../NumberTheory/special-numbers/harmonic-numbers/harmonic-numbers-and-the-euler-mascheroni-consta/abs-harmonic-sub-log-sub-euler-mascheron.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4, Definitions 4.2 and 4.5, Lemma 4.7 and Proposition 4.8 (the lower half of Theorem 4.6).
