# Minimum-norm ridgeless linear regression estimator

Given design matrix $X \in \mathbb{R}^{n \times p}$ and response $y \in \mathbb{R}^n$, the minimum-norm ridgeless least-squares estimator is $\hat{\beta}_{\mathrm{MN}} = X^+ y$, selecting the least-squares minimizer of smallest Euclidean norm.

Let $n \ge 1$ and $p \ge 1$ be integers, let $X \in \mathbb{R}^{n \times p}$ be a design matrix with rows $x_1^\top, \dots, x_n^\top \in \mathbb{R}^p$, and let $y \in \mathbb{R}^n$ be a response vector.

The **minimum-norm (ridgeless) least-squares estimator** is defined via the Moore–Penrose pseudoinverse $X^+ \in \mathbb{R}^{p \times n}$ by

$$
\hat{\beta}_{\mathrm{MN}} = X^+ y = \arg\min\Bigl\{ \|\beta\|_2 : \beta \in \arg\min_{b \in \mathbb{R}^p} \|X b - y\|_2^2 \Bigr\}.
$$

Equivalently, as the ridgeless limit of ridge regression,

$$
\hat{\beta}_{\mathrm{MN}} = \lim_{\lambda \downarrow 0} (X^\top X + \lambda I_p)^{-1} X^\top y = \lim_{\lambda \downarrow 0} X^\top (X X^\top + \lambda I_n)^{-1} y.
$$

## Depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [An interpolant in the span of the data has minimum norm](../../../deep-learning-foundations-and-training/implicit-regularization-of-sgd-in-linear-models/norm-le-of-mem-span-of-interpolates.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Closed form of ridge regression](../../least-squares-ridge-and-lasso-regression/ridge-le-ridge-estimate.md)
- [Closed-form solution of the normal equations](../../least-squares-ridge-and-lasso-regression/normal-inv.md)
- [An interpolant in the span of the data has minimum norm](../../../deep-learning-foundations-and-training/implicit-regularization-of-sgd-in-linear-models/norm-le-of-mem-span-of-interpolates.md)

## Sources

- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Section 1. <https://doi.org/10.1214/21-AOS2133>
