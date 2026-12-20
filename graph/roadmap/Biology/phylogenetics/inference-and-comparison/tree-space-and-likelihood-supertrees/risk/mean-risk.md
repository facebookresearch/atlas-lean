# Mean Risk

The arithmetic average of the one-observation log density ratio integrals. Mathlib
uses a totalized real integral for each term. This is the expected empirical risk when
the ratios satisfy the boundedness condition of `integral_risk_eq_meanRisk`, or more
generally when the individual ratios are integrable.

## Sources

- Ho and Dinh, [arXiv:2105.01723v1, §3](https://arxiv.org/abs/2105.01723v1).
