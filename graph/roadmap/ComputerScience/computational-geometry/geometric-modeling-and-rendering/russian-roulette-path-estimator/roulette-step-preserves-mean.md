# A Russian-roulette step preserves the mean

Let $F$ be a real random variable on a probability space with $\mathbb{E}|F| < \infty$.
Fix a stopping probability $0 \le q < 1$ and a fallback value $c \in \mathbb{R}$.
Independently of $F$, draw a coin $B$ with values in $\{0,1\}$ and survival
probability $\Pr(B=1)=1-q$. The score is

$$
R = \begin{cases}
c & \text{if } B=0, \\
(F-qc)/(1-q) & \text{if } B=1.
\end{cases}
$$

Then $R$ is integrable and $\mathbb{E}R=\mathbb{E}F$. In particular, if $F$ is
unbiased for a real quantity $a$, meaning $\mathbb{E}F=a$, then $R$ is unbiased
for $a$ as well.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Unbiased estimator](../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/is-unbiased.md)

## Proof depends on

- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Conditional expectation of an independent function](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-of-an-independent-variable.md)
- [Law of total expectation](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)

## Sources

- M. Pharr, W. Jakob and G. Humphreys, *Physically Based Rendering: From Theory to Implementation*, 4th ed., MIT Press, 2023, online edition, [§2.2.4](https://pbr-book.org/4ed/Monte_Carlo_Integration/Improving_Efficiency): the two outcomes and the mean calculation for a fixed $q$ and constant $c$.
- E. Veach, [*Robust Monte Carlo Methods for Light Transport Simulation*](https://graphics.stanford.edu/papers/veach_thesis/thesis.pdf), Stanford University PhD thesis, 1997, (2.16), p. 43, on unbiasedness, and §2.7.2, p. 67, for $c=0$ with the coin parameter denoting survival rather than stopping. Veach assumes finite means and variances in §2.3.2, p. 35.
