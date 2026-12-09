# Proportion correct in two-alternative forced choice under the equal-variance Gaussian model

Comparing two independent observations measures the separation between the signal and noise distributions without imposing a yes/no response criterion.

**Theorem.** In a two-alternative forced-choice (2AFC) task, each trial presents one noise interval and one signal interval in random order, and the observer must say which interval held the signal. Suppose the observer receives independent observations $X_N \sim N(0,1)$ from the noise interval and $X_S \sim N(d', 1)$ from the signal interval, for some $d' \in \mathbb{R}$, and chooses the interval with the larger observation. Then the probability of a correct response is

$$
P_C = \Phi\!\left(\frac{d'}{\sqrt{2}}\right),
$$

where $\Phi$ is the standard normal distribution function, whichever interval holds the signal. Equivalently, $d' = \sqrt{2}\, \Phi^{-1}(P_C)$.

## Derivation

The response is correct exactly when $X_S > X_N$. The difference $X_S - X_N$ is normal with mean $d'$ and variance $1 + 1 = 2$, so

$$
P_C = P(X_S - X_N > 0) = P\!\left(\frac{X_S - X_N - d'}{\sqrt{2}} > -\frac{d'}{\sqrt{2}}\right) = \Phi\!\left(\frac{d'}{\sqrt{2}}\right).
$$

The rule compares the two observations with each other, so it involves no yes/no criterion, and the order of the intervals does not change the distribution of $X_S - X_N$.

## Example

An observer with $d' \approx 1.806$ has $P_C \approx 0.899$ in 2AFC. Using the [Gaussian yes/no observer](yes-no-sensitivity-and-bias.md) with equally frequent signal and noise trials, the same observer with the liberal criterion that gives hit rate $0.90$ and false-alarm rate $0.30$ is correct on $(0.90 + 0.70)/2 = 0.80$ of trials. The two proportions correct differ, but both tasks give the same $d'$: proportion correct is not a task-free measure of sensitivity, while $d'$ is the common parameter.

## Expansion

Statement prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

Proof prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Sources

- H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures", *Behavior Research Methods, Instruments, & Computers* 31(1) (1999), 137–149: section "Comparing performance across different types of tasks", Equation 11, $A_{d'} = \Phi(d'/\sqrt{2})$, which equals the 2AFC proportion correct when the equal-variance Gaussian assumptions hold, p. 143; forced-choice proportion correct as a measure unaffected by response bias, p. 141 (citing Green and Swets, 1966, pp. 45–49).

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/10495845/).
