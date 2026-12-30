# First-allele frequency in an Ewens sample and its Beta limit

In one nested CRP with fixed $\theta>0$, let $J_n$ be the size of the
block containing customer one after $n\ge1$ customers. With
$x^{(r)}=\prod_{i=0}^{r-1}(x+i)$ and empty product one,

$$\mathbb P(J_n=j)=\binom{n-1}{j-1}
 \frac{(j-1)!\,\theta^{(n-j)}}{(1+\theta)^{(n-1)}},
 \qquad 1\le j\le n.$$

Moreover $J_n/n\to W$ almost surely, where
$W\sim\operatorname{Beta}(1,\theta)$ has density
$\theta(1-x)^{\theta-1}$ on $(0,1)$. The finite expectation is
$\mathbb E[J_n/n]=(n+\theta)/(n(1+\theta))$, so its limit is
$1/(1+\theta)$. At $n=2$, $\mathbb P(J_2=2)=1/(1+\theta)$.

## Depends on

- [CRP seating law](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md)
- [One-step transition in the nested CRP](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-step.md)

## Proof depends on

- [Probability of joining a specified table](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/seat-weight.md)
- [Blackwell–MacQueen predictive rule for the two membership outcomes](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/blackwell-mac-queen-succ-pi.md)
- [Probability of a specified sequence of urn draws](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/blackwell-mac-queen-singleton.md)
- [Beta-function ratios as rising factorials](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-add-nat-div-beta.md)
- [Martingale convergence for the bounded process $J_n/(n+\theta)$](../../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Independence of product coordinates](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Mixed moments of the Beta law](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-pow-mul-one-sub-pow-beta-measur.md)
- [Equality of process laws from finite-dimensional distributions](../../../../Probability/stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Variance of a binomial count](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md)
- [Chebyshev’s inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [First Borel–Cantelli lemma](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Mean of the Beta law](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-id-beta-measure.md)

## Sources

- N. Berestycki, *Recent progress in coalescent theory* (2009), <https://arxiv.org/abs/0909.3985>, Section 1.3.1, proof of Theorem 1.5. The finite law, exact urn normalization and Beta-mixture convergence argument are written out above.
- N. Berestycki, *Recent Progress in Coalescent Theory* (2009), [arXiv:0909.3985v1](https://arxiv.org/abs/0909.3985v1), §1.3.1, (6) on p. 16 and (8) on p. 17 for the Beta density and the seating rule, and the proof of Theorem 1.5 on p. 18 for the two urn colours. The main result, including the finite law and its mean, is derived here.
