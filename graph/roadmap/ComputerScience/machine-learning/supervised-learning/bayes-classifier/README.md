# Bayes classifier

- [The 0-1 loss](zero-one-loss.md)
- [Expected 0-1 loss of a fixed prediction](lintegral-zero-one-loss.md)
- [Integrating the 0-1 loss over the prediction](lintegral-zero-one-loss-right.md)
- [The 0-1 risk of a deterministic classifier](avg-risk-zero-one-loss-deterministic.md)

## Countable

- [Posterior argmax classifier](is-posterior-argmax.md)
- [A posterior argmax classifier is an argmin estimator for the 0-1 loss](is-argmin-estimator.md)
- [Posterior argmax classifiers are exactly the argmin estimators for the 0-1 loss](is-posterior-argmax-iff-is-argmin-estima.md)
- [The Bayes classifier is optimal](is-bayes-estimator.md)
- [A posterior argmax classifier has minimal 0-1 risk](avg-risk-le.md)
- [MAP classifiers are posterior argmax classifiers](is-posterior-argmax-of-is-map.md)

## Finite

- [Existence of a posterior argmax classifier](exists-is-posterior-argmax.md)
- [The Bayes risk for the 0-1 loss](bayes-risk-zero-one-loss.md)
- [Posterior argmax classifiers pick a MAP class](is-posterior-argmax-iff-forall-is-map.md)
- [Under a uniform prior, posterior argmax classifiers pick a maximum-likelihood class](is-posterior-argmax-iff-forall-is-mle-of.md)

## Unequal costs and evaluation

With different penalties for the two errors, compare [the risks of the two decisions](../../../../Probability/bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/bayes-rule-for-binary-classification.md) rather than choosing the more probable class. After fixing the rule, use the labelled test sample to measure its errors and their costs:

- [Confusion Count](confusion-count.md)
- [Error and cost from confusion counts](error-and-cost-from-confusion-counts.md)
- [Fast learning rates for plug-in classifiers](fast-rates-plug-in-classifiers.md)
