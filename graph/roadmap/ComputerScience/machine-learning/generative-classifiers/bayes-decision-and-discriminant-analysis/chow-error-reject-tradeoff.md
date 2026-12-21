# Error-reject tradeoff for Chow's rule

Fix a joint law of the observation $X$ and label $Y\in\{1,\ldots,K\}$, with $K\ge 1$ finite. Write $p_k(x)=\mathbb P(Y=k\mid X=x)$ for the posterior probabilities and set $Z=1-\max_k p_k(X)$. At $0\le t\le 1-1/K$, Chow's rule rejects on $Z>t$ and accepts on $Z\le t$. Let $E(t)$ be the probability of a wrong, accepted prediction and write $R(u)=\mathbb P(Z>u)$ for real $u$, so $R(t)$ is the rejection probability.

Use the Lebesgue–Stieltjes measure $\mu$ of $1-R$, with $\mu((a,b])=R(a)-R(b)$ for real $a<b$. The target is to recover the error curve from the rejection curve, including any jump at the upper endpoint:

$$
E(t)=\int_{(0,t]} s\,\mu(ds).
$$

## Expansion

1. Verify a source for the tradeoff and record a proof with this endpoint convention.
2. Express the accepted error in terms of the law of $Z$, treating atoms at $0$ and $t$ explicitly. Establish the identity and the monotonicity of the error-reject tradeoff.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [Construction of measures on ℝ](../../../../Probability/foundations/probability-measures-from-distribution-functions/stieltjes-measure-construction.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)

## Sources

- Interval convention for the measure: `stieltjes_measure_construction` in `library/MathlibExt/Probability/StieltjesMeasureConstruction.lean`.
- Tradeoff target: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
- Error and rejection probabilities and threshold convention: H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §2, p. 3, (1) and §3.1, p. 4, (6).
