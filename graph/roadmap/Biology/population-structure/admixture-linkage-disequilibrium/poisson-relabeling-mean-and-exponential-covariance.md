# Stationary mean and exponential covariance in the Poisson-relabeling model

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md),
fix a recombination-exposure parameter $T>0$ per Morgan and an ancestry
proportion $\alpha\in[0,1]$. Let $I_x$ be the ancestry indicator at position
$x\in\mathbb R$. The [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
and covariance satisfy

$$
\mathbb E[I_x]=\alpha,\qquad
\operatorname{Cov}(I_x,I_y)=\alpha(1-\alpha)e^{-T|x-y|}
$$

for every $x,y\in\mathbb R$. For $\alpha>0$, the conditional probability satisfies

$$
\mathbb P(I_y=1\mid I_x=1)=\alpha+(1-\alpha)e^{-T|x-y|}.
$$

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Equivalence of Poisson relabeling and a two-state spatial Markov chain](poisson-relabeling-two-state-markov-equivalence.md)
- [Bernoulli distribution on the Booleans](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md)

## Expansion

- Define covariance of two real random variables (used without proof in Gravel, 2012, arXiv:1202.4811v2, Appendix 3, p. 29).
- Prove that the stationary two-state continuous-time Markov chain with transition rate $q_1 \ge 0$ from $0$ to $1$ and $q_2 \ge 0$ from $1$ to $0$ ($q_1 + q_2 > 0$) and stationary proportion $\alpha = q_1/(q_1+q_2)$ satisfies $\mathbb P(I_y=1\mid I_x=1) = \alpha + (1-\alpha)e^{-(q_1+q_2)|x-y|}$ for $\alpha > 0$ (stated without proof in Gravel, 2012, arXiv:1202.4811v2, Appendix 3, p. 29).

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, Appendix 3, p. 618; <https://arxiv.org/abs/1202.4811>, Appendix 3.
