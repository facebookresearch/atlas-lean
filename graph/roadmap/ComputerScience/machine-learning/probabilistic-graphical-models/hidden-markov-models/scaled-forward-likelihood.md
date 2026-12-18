# The likelihood is the product of the forward normalizers

Let $x_0,\ldots,x_t$ be a word of length $t+1$, with integer $t\ge 0$,
for a normalized hidden Markov model with finite state and observation
sets. Let $L_t$ denote its likelihood, the sum of the joint weights of
this word and each possible state path. For $0\le u\le t$, let $c_u$ be
the sum of the weights at step $u$ of the scaled forward recursion before
dividing by that sum. If all these normalizers are positive, then

$$
L_t=\prod_{u=0}^t c_u.
$$

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Joint weight of a state path and the observations](path-prob.md)
- [Likelihood of the observations](likelihood.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)

## Proof depends on

- [Recovering the forward variables from their scaled values](scaled-forward-product.md)
- [The forward algorithm computes the likelihood](likelihood-eq-sum-forward.md)

## Sources

- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=648), Springer, 2006, §13.2.4, (13.56)–(13.59) and (13.63).
- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=12), San Jose State University, 12 April 2021, §6, p. 12, the likelihood formula between (14) and (15), with the reciprocal multipliers of §7, step 2, pp. 13–14.
