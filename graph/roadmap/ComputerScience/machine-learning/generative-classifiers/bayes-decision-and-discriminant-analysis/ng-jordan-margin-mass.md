# Label-dependent mass near the naive Bayes threshold

For $n\ge 1$ binary or bounded continuous features, let $L_\infty$ be the population naive Bayes log odds, assuming $0<\pi_T<1$ and either $0<q_{ib}<1$ for all $i,b$ (binary inputs) or $\sigma_i^2>0$ for all $i$ (continuous inputs), so that $L_\infty$ is defined on the whole input cube. For $\tau\ge 0$, Ng and Jordan use the following probability under the joint data law of $(X,Y)$:

$$
G(\tau)=\Pr\big(
\{Y=T,\ 0\le L_\infty(X)\le \tau n\}
\cup\{Y=F,\ -\tau n\le L_\infty(X)\le 0\}
\big).
$$

Both intervals include zero, regardless of the label.

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §3, PDF p. 4, definition of $G$ in Theorem 4.
