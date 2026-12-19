# Scaled forward recursion: exact log-likelihood and filtering identities

Consider a normalized hidden Markov model with finite state and observation
sets. For observations $x_0,x_1,\ldots$, write $c_u$ for the sum of the
weights before normalization at step $u$ of the scaled forward recursion,
starting at $u=0$. The conditional filter at time $u$ means the law of
the hidden state given the observed prefix $x_0,\ldots,x_u$, with
conditioning by the ratio of joint to marginal probability.

For prefixes with positive normalizers, the identities in exact real
arithmetic are listed separately:

- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)
- [Log-likelihood from the scaled forward recursion](scaled-forward-log-likelihood.md)
- [Scaled forward variables give the filtering distribution](scaled-forward-filter.md)

If the first zero normalizer occurs at $u$, that prefix and every longer
prefix have likelihood zero; the conditional filter is not defined there.

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Joint distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-pmf.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)
- [Likelihood of the observations](likelihood.md)

## Proof depends on

- [Forward variables of a hidden Markov model](forward.md)
- [Recovering the forward variables from their scaled values](scaled-forward-product.md)
- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)
- [Log-likelihood from the scaled forward recursion](scaled-forward-log-likelihood.md)
- [Scaled forward variables give the filtering distribution](scaled-forward-filter.md)
- [The forward algorithm computes the likelihood](likelihood-eq-sum-forward.md)
- [Observation marginal mass as a real number](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/obs-marginal-apply-to-real.md)

## Expansion

Treat the first zero normalizer, including $u=0$, and its effect on the likelihood and conditional filter for that prefix and all its extensions.

## Sources

- L. R. Rabiner, "A tutorial on hidden Markov models and selected applications in speech recognition", Proceedings of the IEEE 77 (1989), 257–286, <https://doi.org/10.1109/5.18626> (scaling).
- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=11), San Jose State University, 12 April 2021, §6, pp. 11–12, for the reciprocal multipliers $1/c_u$ and (13)–(15); §7, step 2, pp. 13–14, for the scaled recursion and step 4, p. 14, for the posterior at the end of the word.
- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=647), Springer, 2006, §13.2.4, (13.55)–(13.59), for the filter and normalizers when the divisions are defined.
