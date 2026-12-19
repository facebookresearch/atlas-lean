# Error-reject tradeoff for Chow's rule

For a fixed law of the observation $X$ and label $Y\in\{1,\ldots,K\}$, with $K\ge 1$ finite, vary the parameter $t$ of Chow's rule over $[0,1-1/K]$. Write $E(t)$ for the probability of a wrong, non-rejected prediction and $R(t)$ for the probability of rejection. A largest posterior probability equal to $1-t$ counts as acceptance.

The target is to recover the error curve from the rejection curve by the Stieltjes identity

$$
E(t)=-\int_0^t s\,dR(s).
$$

## Expansion

1. Express both probabilities using the distribution of the largest posterior probability, accounting for any mass at the threshold.
2. Establish the integral identity, including its endpoint convention at jumps, and the monotonicity of the error-reject tradeoff.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [RSIntegrable](../../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/the-riemann-stieltjes-integral/rsintegrable.md)
- [Rs Integral](../../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/the-riemann-stieltjes-integral/rs-integral.md)

## Proof depends on

- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)

## Sources

- Tradeoff target: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
- Error and rejection probabilities and threshold convention: H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §2, p. 3, (1) and §3.1, p. 4, (6).
