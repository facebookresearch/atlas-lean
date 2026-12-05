# Conditional Brier risk at the available information

A forecaster allowed to use a fixed collection of observations minimizes squared probability loss by reporting the conditional event probability. The excess risk measures only how far the report is from that probability.

**Theorem.** On a probability space let $Y$ be a measurable $\{0,1\}$-valued random variable. For a sub-sigma-algebra $\mathcal F$, let $p=\mathbb E[Y\mid\mathcal F]$ and let the report $q$ be an $\mathcal F$-measurable random variable in $[0,1]$. Use the one-indicator loss $(Y-q)^2$. Almost surely,

$$
\mathbb E[(Y-q)^2\mid\mathcal F]=p(1-p)+(q-p)^2.
$$

## Proof

Since $Y^2=Y$, expansion of the square, linearity and taking known factors outside the conditional expectation give $p-2qp+q^2$. Completing the square gives the identity, including at $p=0$ and $p=1$. All terms are bounded up to null sets. Taking expectations shows that excess risk is $\mathbb E[(q-p)^2]$, which vanishes exactly when $q=p$ almost surely. Reports can disagree on a null event without increasing risk.

## Worked check

In a score stratum with conditional event probability $1/4$, reporting $1/2$ instead adds $1/16$ to the one-indicator expected loss. This is a statement about expectation: on a single positive realization the less accurate probability can have smaller realized loss.

## Depends on

- [Conditional expectation given a sigma-field](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional expectation given a sigma-field](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Sources

- R. Durrett, [*Probability: Theory and Examples*, fifth edition](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), §4.1, Theorems 4.1.14–15 (taking out a measurable factor and least-squares optimality).

- Gneiting and Raftery (2007), [“Strictly Proper Scoring Rules, Prediction, and Estimation,” §3.1, Example 1](https://courses.cs.duke.edu/spring17/compsci590.2/Gneiting2007jasa.pdf), p. 363: the categorical quadratic **reward** is negative squared distance to the observed outcome vector; its divergence is squared Euclidean distance. The binary, one-indicator **loss** has half the magnitude and opposite orientation to the reward.
- H. Pishro-Nik (2014), [§5.1.5, Conditional Expectation](https://www.probabilitycourse.com/chapter5/5_1_5_conditional_expectation.php), conditional variance as the conditional second moment minus the squared conditional mean. The identity above applies this decomposition to a binary outcome and a report known at forecast time.
