# The Bayes-UCB quantile is at most the KL-UCB index

Let $m$ and $s$ be integers with $0 \le s < m$, and let $0 < \gamma < 1$.
For $s$ successes in $m$ Bernoulli trials with a uniform prior, write $Q$ for the
quantile function of $\mathrm{Beta}(s+1,m-s+1)$. Let $d$ denote binary relative entropy
in nats, with $0\ln(0/y)=0$ for $y\ge 0$ and $x\ln(x/0)=+\infty$ for $x>0$.
In particular, $d(s/m,1)=+\infty$ since $s<m$. Then

$$
Q(1-\gamma) \le
\max\{x \in [s/m,1] : m\,d(s/m,x) \le \ln(1/\gamma)\}.
$$

Here zero successes are allowed. The page uses a closed lower endpoint in the maximum
and takes at least one failure, so that the source's search above $s/m$ is nonempty.

## Depends on

- [Empirical Bernoulli mean](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/empirical-bernoulli-mean.md)
- [Beta law with integer parameters as a density](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure-nat-eq-with-density.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Binary Relative Entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Distribution function of a beta law with integer parameters](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure-nat-real-iic.md)
- [Binary relative entropy controls both Poisson-binomial tails](../../../../InformationTheory/not-yet-classified/part-02/poisson-binomial-kl-tails.md)
- [Convexity of the binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Sources

- E. Kaufmann, O. Cappé and A. Garivier, [*On Bayesian Upper Confidence Bounds for Bandit Problems*](https://proceedings.mlr.press/v22/kaufmann12/kaufmann12.pdf),
  AISTATS 2012, PMLR 22, Lemma 1 (p. 596), upper inequality only. Appendix A (pp. 597–598)
  gives the comparison for tail probability $\gamma$ before substituting the algorithm's
  level, with beta parameters $a=s+1$ and $b=m-s+1$. The proof uses the beta–binomial
  identity and the upper bound in (4) on p. 596. The linked tail bound covers interior
  thresholds; (4) also covers the endpoint needed for $s=0$.
- S. Agrawal and N. Goyal, [*Analysis of Thompson Sampling for the Multi-armed Bandit Problem*](https://proceedings.mlr.press/v23/agrawal12/agrawal12.pdf),
  COLT 2012, PMLR 23, §1.2 (p. 39.3), for the uniform prior and posterior parameters,
  and Appendix B, Fact 1 (p. 39.14), for the beta–binomial identity.
- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf),
  COLT 2011, PMLR 19, §2 (p. 362), for the boundary conventions of $d$ and the maximum
  over the closed unit interval.
