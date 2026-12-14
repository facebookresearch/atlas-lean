# Stationary mean and exponential covariance in the Poisson-relabeling model

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md),
fix a recombination-exposure parameter $T>0$ per Morgan and an ancestry
proportion $\alpha\in[0,1]$. Let $I_x$ be the ancestry indicator at position
$x\in\mathbb R$. For every $x,y\in\mathbb R$,

$$
\mathbb P(\text{no candidate relabeling point between }x\text{ and }y)
=e^{-T|x-y|}.
$$

The [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
and covariance satisfy

$$
\mathbb E[I_x]=\alpha,\qquad
\operatorname{Cov}(I_x,I_y)=\alpha(1-\alpha)e^{-T|x-y|}.
$$

For $\alpha>0$, the equivalent conditional-probability formula is

$$
\mathbb P(I_y=1\mid I_x=1)=\alpha+(1-\alpha)e^{-T|x-y|}.
$$

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- Poisson zero-count probability on an interval of length $|x-y|$
- [Bernoulli random variable](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md) interval labels with parameter $\alpha$, independent of the candidate points
- Equality of labels within one candidate interval
- Independence of labels on distinct candidate intervals
- Total expectation and the identity $\operatorname{Cov}(I_x,I_y)=\mathbb E[I_xI_y]-\mathbb E[I_x]\mathbb E[I_y]$

## Expansion

Compute the probability $e^{-T|x-y|}$ of zero candidate relabeling points between $x$ and $y$. Deduce $\mathbb E[I_x]=\alpha$ from stationarity. Compute $\mathbb E[I_xI_y]$ by conditioning on whether a candidate point falls between $x$ and $y$ to obtain $\operatorname{Cov}(I_x,I_y)=\alpha(1-\alpha)e^{-T|x-y|}$, and deduce the conditional probability for $\alpha>0$.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Appendix 3, equation (x2x2) and the following two-state Markov conditional-probability formula.
