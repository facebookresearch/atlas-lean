# Reading conditional Brier risk through least squares

Start from the [Pythagorean identity for the conditional mean](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-eq-integral-sq-sub-cond.md). It is an identity for **integrated** loss. This worked example derives a different quantity: the expected loss conditional on the information available when the forecast is issued.

## The source result

On a probability space, let $Y$ be a measurable binary outcome, $\mathcal F$ a sub-sigma-algebra, $p=\mathbb E[Y\mid\mathcal F]$ and $q$ an $\mathcal F$-measurable report in $[0,1]$. Both outcome and report are square-integrable. Applying the Pythagorean identity gives

$$
\mathbb E[(Y-q)^2]=\mathbb E[(Y-p)^2]+\mathbb E[(p-q)^2].
$$

Durrett, §4.1, Theorem 4.1.15 and its proof, identify conditional expectation as a minimizer of **expected** squared error and give this sum-of-squares argument. This is the existing least-squares result, not a second theorem about how well a clinical predictor performs.

## Expansion: derive the conditional risk for a binary outcome

Do not infer equality of conditional losses merely from equality of their integrals. Instead, expand the square *inside* the conditional expectation. Since $Y^2=Y$ and $q$ is known given $\mathcal F$, conditional linearity and the pull-out property (Durrett, Theorem 4.1.14) give $p-2qp+q^2$ almost surely. Completing the square yields the binary one-indicator Brier identity

$$
\mathbb E[(Y-q)^2\mid\mathcal F]=p(1-p)+(q-p)^2\quad\text{almost surely}.
$$

All terms are bounded up to null sets; this includes $p=0$ and $p=1$. The formula separates the outcome variation left at forecast time from the penalty for reporting something other than $p$. The resulting excess expected loss vanishes exactly when $q=p$ almost surely. Disagreement on a null event cannot make a report worse.

## Worked check

In a stratum with event probability $1/4$, reporting $1/2$ rather than $1/4$ adds $1/16$ to the conditional expected loss. On a single positive realization the first report nevertheless has the smaller realized loss. Strict propriety compares expectations, not individual outcomes.

## Depends on

- [Conditional expectation given a sigma-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional expectation given a sigma-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Pythagorean identity for the conditional mean](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-eq-integral-sq-sub-cond.md) (the integrated starting point, not a proof of the conditional identity).

## Sources

- R. Durrett, [*Probability: Theory and Examples*, fifth edition](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), §4.1, Theorems 4.1.14–15 and their proofs.
- Gneiting and Raftery (2007), [“Strictly Proper Scoring Rules, Prediction, and Estimation”](https://doi.org/10.1198/016214506000001437), [open text, §3.1, Example 1, p. 363](https://courses.cs.duke.edu/spring17/compsci590.2/Gneiting2007jasa.pdf): the categorical reward is the negative sum of squared coordinate errors and its divergence is squared Euclidean distance. For a binary report, negating the reward and dividing by two gives the one-indicator loss used here. The example is not a statement about conditioning on a sigma-algebra.
