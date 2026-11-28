# Batch observations and class-relative hiding

For a family of polynomial commitment interfaces, fix two classes of binding reports and a class of fresh-value predictors. Require negligible conflict probability for each family in each binding class. In computational mode, require negligible total fresh-prediction probability for each predictor family when it chooses its batch before commitment. In unconditional mode, require instead, at every parameter and generated public key, that for every fixed batch the full observation give no more information about any fresh value than the disclosed indices and values. The supplied classes need not be all PPT algorithms; an empty class imposes no tests.

## Idea

A requester chooses indices, sees the commitment and the answers actually disclosed, then predicts a value elsewhere. Even an observer who learns nothing extra can guess correctly. The probability of a correct guess and the information supplied by the commitment are therefore different quantities.

## Statements

- [Polynomial Commitment Relative Batch](polynomial-commitment-relative-batch.md)
- [Polynomial Commitment Batch](polynomial-commitment-batch.md)
- [Polynomial Commitment Disclosed Indices](polynomial-commitment-disclosed-indices.md)
- [Polynomial Commitment View](polynomial-commitment-view.md)
- [Polynomial Commitment Requested Trace](polynomial-commitment-requested-trace.md) — A contrasting timing rule: one batch chosen after the commitment, before replies.
- [Honest observations of a polynomial commitment](polynomial-commitment-observation.md)
- [Polynomial Commitment Predictor](polynomial-commitment-predictor.md)
- [Polynomial Commitment Fresh Prediction](polynomial-commitment-fresh-prediction.md)
- [Polynomial Commitment Prediction](polynomial-commitment-prediction.md)
- [Polynomial Commitment Blind Guess](polynomial-commitment-blind-guess.md)
- [Polynomial Commitment Uniform Rule](polynomial-commitment-uniform-rule.md)
- [Polynomial Commitment Prediction Average](polynomial-commitment-prediction-average.md) — Computes the baseline averaged over setup for an always-fresh uniform rule.
- [Polynomial commitment unconditional hiding](polynomial-commitment-unconditional-hidi.md) — The information comparison used in unconditional mode.
- [Polynomial Commitment Report Probability](polynomial-commitment-report-probability.md)
- [Polynomial Binding Reports](polynomial-binding-reports.md)
- [Evaluation Binding Reports](evaluation-binding-reports.md)
- [Polynomial Commitment Hiding Mode](polynomial-commitment-hiding-mode.md)
- [Polynomial Commitment Fixed Prime](polynomial-commitment-fixed-prime.md) — A consequence for computational hiding when an always-fresh uniform rule is admitted.

## Background

- [Polynomial commitment interface and correctness](../polynomial-commitment-interface/README.md)
