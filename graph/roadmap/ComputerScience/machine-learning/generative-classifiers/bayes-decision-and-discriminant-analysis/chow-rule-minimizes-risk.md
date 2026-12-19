# Chow's rule minimizes the penalized risk

Let $(X,Y)$ have a probability law on $\mathcal X\times\{1,\ldots,K\}$, where $\mathcal X$ is a measurable space and $K\ge 1$ is finite. Fix $0\le c<1$ and put $d=c/(1-c)$. Let $(h^*,r_d)$ be Chow's rule for the conditional distribution of $Y$ given $X$: it rejects when the largest posterior probability is strictly less than $1-d$ and otherwise predicts a maximizing label.

For every measurable selective classifier $(h,r)$, the penalized risks satisfy

$$
L_c(h^*,r_d)\le L_c(h,r),\qquad L_c(h,r)=(1-c)E(h,r)+cR(r),
$$

where $E(h,r)$ is the probability of accepting and predicting incorrectly and $R(r)$ is the probability of rejection.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)

## Proof depends on

- [Existence of a posterior argmax classifier](../../supervised-learning/bayes-classifier/exists-is-posterior-argmax.md)
- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)
- [Bayes risk over a finite action space](../../../../Probability/bayesian-statistics/decision-theory/measurable-bayes-actions-over-a-finite-action-sp/bayes-risk-eq-lintegral-i-inf-of-finite.md)

## Sources

- H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §3.1, p. 4, (4) and the selective classification case (6) with $c_{\mathrm{out}}=0$ and $c_{\mathrm{in}}=c$; Appendix A, p. 15, proof of Lemma 3.1 for the comparison of conditional risks.
- Original optimality result: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
