# Bayes omnipredictor

A Bayes forecast is simultaneously an omnipredictor for every
loss in `L`, with error `η` when each data-independent action map `k ℓ` is `η`-optimal under
every Bernoulli forecast. With `η = 0`, the action maps are exact minimizers and the error is
zero. The predictor is shared across the loss family; the loss can be chosen after learning.

The action infimum ranges over all real actions. An interval-restricted action is allowed
only if its loss is within `η` of this unrestricted infimum, including the restriction cost.
Neither action nor comparator infima need be attained, and minimizer ties are unrestricted.

This is the measurable, integrable formulation: the forecast, action maps, comparator
functions and loss sections are measurable, and every risk in the guarantee is integrable.
The Bayes condition is equality almost everywhere with the conditional expectation of the
zero-one label given the feature sigma-algebra. Infima are taken in `EReal` to handle empty
or unbounded-below classes without the default-value convention for real infima.

## Sources

- P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS 2022, arXiv:2109.05389, Definition 4.1 and Lemma 4.2; P. Gopalan, L. Hu, M. P. Kim, O. Reingold and U. Wieder, *Loss Minimization through the Lens of Outcome Indistinguishability*, ITCS 2023, arXiv:2210.08649, Definition 3.7.
