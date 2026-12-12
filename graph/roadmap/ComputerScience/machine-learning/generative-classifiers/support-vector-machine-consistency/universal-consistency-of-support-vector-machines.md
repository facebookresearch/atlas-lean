# Steinwart's universal consistency of support vector machines

Soft-margin support vector machines with a universal kernel are universally consistent when the regularization parameter tends to zero slowly enough.

**Theorem (Steinwart).** Let $\mathcal X$ be a compact metric space, $(X,Y)\in\mathcal X\times\{-1,1\}$ with any Borel distribution $P$, and let $k$ be a continuous universal kernel on $\mathcal X$ (its RKHS $H$ is dense in $C(\mathcal X)$). For data $D_n$ of size $n$ and $\lambda>0$ let

$$
f_{D_n,\lambda}=\arg\min_{f\in H,\,b\in\mathbb R}\ \lambda\|f\|_H^2+\frac1n\sum_{i=1}^n\big(1-Y_i(f(X_i)+b)\big)_+
$$

(with offset $b$; the version without offset is analogous). If $\lambda_n\to0$ and $n\lambda_n^2/\log n\to\infty$ (or, for kernels with suitably small covering numbers, the weaker condition $n\lambda_n\to\infty$), then the risk of $\operatorname{sign}(f_{D_n,\lambda_n}+b_{D_n,\lambda_n})$ converges to the Bayes risk $L^*$ in probability, for every $P$. The same holds for regularized kernel classifiers with any convex classification-calibrated loss of suitable growth.

## Expansion

Define universal kernels and the regularized empirical risk minimizer in the RKHS. Show that the approximation error $\inf_{f\in H}(\lambda\|f\|^2+R_\phi(f))-R_\phi^*$ tends to zero by density of $H$ in $C(\mathcal X)$ and Lusin-type approximation of $\eta$-dependent minimizers. Control the estimation error by a concentration inequality for the regularized minimizer, using $\|f_{D,\lambda}\|_H\le\lambda^{-1/2}$, and transfer $\phi$-consistency to 0–1 consistency via classification calibration of the hinge loss.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- I. Steinwart, *Consistency of support vector machines and other regularized kernel classifiers*, IEEE Transactions on Information Theory 51(1) (2005), main consistency theorems. <https://doi.org/10.1109/TIT.2004.839514>
