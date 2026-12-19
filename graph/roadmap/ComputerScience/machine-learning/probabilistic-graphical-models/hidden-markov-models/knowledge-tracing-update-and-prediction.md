# Bayesian knowledge tracing update and prediction

In the two-state hidden Markov model for Bayesian knowledge tracing, let the
initial mastery, learning, guess and slip probabilities be $p_0,\ell,g,s\in[0,1]$.
Fix an integer $j\ge 1$ and a response history $o_1,\ldots,o_j$ of positive
probability under its joint path law. Let $p$ be the probability of mastery at
opportunity $j$ given the first $j-1$ responses, so $p=p_0$ for $j=1$.

Then the probability $q$ of mastery at opportunity $j$ conditional on all $j$
responses, before the learning transition, is

$$
q=\begin{cases}
\dfrac{p(1-s)}{p(1-s)+(1-p)g} & \text{if }o_j=1\text{ (correct)},\\[6pt]
\dfrac{ps}{ps+(1-p)(1-g)} & \text{if }o_j=0\text{ (incorrect)}.
\end{cases}
$$

Only the case of the observed response $o_j$ is asserted, and its denominator
is positive. Given the same history, the predicted probability of mastery at
opportunity $j+1$ is

$$
p'=q+(1-q)\ell.
$$

## Depends on

- [Mastery probabilities in Bayesian knowledge tracing](knowledge-tracing-mastery-probabilities.md)
- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Joint distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-pmf.md)
- [Conditional Probability](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md)

## Proof depends on

- [Forward variables of a hidden Markov model](forward.md)
- [Forward-backward smoothing is a joint-to-likelihood ratio](smoothed-eq.md) with no future observations ($k=0$).
- [Observation marginal of the joint distribution is the likelihood](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/obs-marginal-apply.md)
- [The forward algorithm computes the likelihood](likelihood-eq-sum-forward.md)

## Background

- [One step of the tabulated forward algorithm](forward-step.md)
- [Bayesian filtering equations](../../../../Probability/bayesian-statistics/bayesian-filtering-equations.md): the general filtering result.

## Sources

- B. van de Sande, [*Properties of the Bayesian Knowledge Tracing Model*](https://jedm.educationaldatamining.org/index.php/JEDM/article/download/35/pdf_27#page=5), Journal of Educational Data Mining 5(2) (2013), 1–10, February 2017 revision, §4, p. 5, (8) and (9) for the two response cases and (10) for prediction.
- S. Särkkä, [*Bayesian Filtering and Smoothing*](https://users.aalto.fi/~ssarkka/pub/cup_book_online_20131111.pdf#page=74), Cambridge University Press, 2013, author's copy, §4.2, Theorem 4.1 and proof, pp. 54–56, (4.11)–(4.16), for discrete prediction and conditioning with positive evidence.
