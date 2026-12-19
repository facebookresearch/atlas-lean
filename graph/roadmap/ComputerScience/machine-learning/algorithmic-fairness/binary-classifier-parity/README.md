# Predictive parity and error-rate balance for binary classifiers

Predictive parity compares groups among people who receive a positive prediction.
Error-rate balance instead compares groups separately for each true label.
The two criteria use different conditioning events.

- [Predictive parity](predictive-parity.md)
- [Error-rate balance](error-rate-balance.md)
- [Error-rate balance is equivalent to equalized odds for binary predictions](error-rate-balance-iff-equalized-odds.md)
- [Calibration within groups implies predictive parity for binary scores](calibration-implies-predictive-parity.md)

## Related topics

- [Group fairness criteria for scores and classifiers](../group-fairness-criteria-for-scores-and-classifiers.md)
- [Predictive parity versus error-rate balance](../predictive-parity-versus-error-rate-balance.md)

## Sources

- A. Chouldechova, *Fair prediction with disparate impact: A study of bias in recidivism prediction instruments*, [arXiv:1703.00056v1](https://arxiv.org/pdf/1703.00056v1), §2.1, pp. 3–4, Definitions 1–4: score calibration, predictive parity, error-rate balance and statistical parity. Journal edition: [*Big Data* 5(2), 2017](https://doi.org/10.1089/big.2016.0047) (not read; unverified).
- J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair Determination of Risk Scores*, [ITCS 2017](https://drops.dagstuhl.de/storage/00lipics/lipics-vol067-itcs2017/LIPIcs.ITCS.2017.43/LIPIcs.ITCS.2017.43.pdf), p. 43:5, and [arXiv:1609.05807v2](https://arxiv.org/pdf/1609.05807v2), p. 4, conditions (A), (B) and (C): calibration within groups and the two class-conditional mean score criteria.
- M. Hardt, E. Price and N. Srebro, *Equality of Opportunity in Supervised Learning*, [NeurIPS 2016](https://papers.nips.cc/paper_files/paper/2016/file/6a9659feb1216f14f7384ba499518b38-Paper.pdf), pp. 2–3, Definition 2.1 and (2.1), and [authors' version of 7 October 2016](https://home.ttic.edu/~nati/Publications/HardtPriceSrebro2016.pdf), p. 3, Definition 2.1 and the following display: equalized odds and its binary form.
