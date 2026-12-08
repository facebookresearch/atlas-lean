# Equivalence of SVM and minimum-norm interpolation in overparameterized classification

Under Muthukumar et al.'s spectral support-vector proliferation condition on the covariance eigenvalues $\lambda$, every training point becomes a support vector and the hard-margin SVM coincides with minimum-$\ell_2$-norm interpolation of the binary labels; in the bi-level model, the interpolator of binary labels can classify well while the interpolator of real responses fails at regression.

Consider binary linear classification in $\mathbb{R}^d$ with $n$ i.i.d. Gaussian covariates $x_i \sim \mathcal{N}(0, \Sigma)$ ($\Sigma = \operatorname{diag}(\lambda_1, \dots, \lambda_d) \succ 0$) and binary labels $y_i \in \{-1, +1\}$. Compare:

- the hard-margin $\ell_2$ SVM classifier $\hat{w}_{\mathrm{SVM}}$ minimizing $\|w\|_2$ subject to $y_i \langle w, x_i \rangle \ge 1$, and
- the minimum-$\ell_2$-norm interpolator of the binary labels $\hat{w}_{2,\mathrm{binary}} = X^\top (X X^\top)^{-1} y$.

1. **Support-vector proliferation (Muthukumar et al., Theorem 11, Condition (11)).** Whenever the covariance eigenvalues satisfy

    $$
    \|\lambda\|_1 \ge 72 \bigl(\|\lambda\|_2 \, n \sqrt{\ln n} + \|\lambda\|_\infty \, n \sqrt{n} \ln n + 1\bigr)
    $$

    then with probability at least $1 - 2 / n$, *simultaneously for every* label vector $y \in \{\pm 1\}^n$, every training example is a support vector and $\hat{w}_{\mathrm{SVM}} = \hat{w}_{2,\mathrm{binary}}$.

    In the isotropic case $\Sigma = I_d$, if $d > 10 n \ln n + n - 1$ (their condition (12)), then *for each fixed* label vector $y \in \{\pm 1\}^n$ independent of the features, with probability at least $1 - 2 / n$ every training example is a support vector and $\hat{w}_{\mathrm{SVM}} = \hat{w}_{2,\mathrm{binary}}$. This second statement does not cover labels that depend on the features.

2. **Classification–regression separation (Theorem 13).** Assume the 1-sparse model: the true parameter is $\alpha^* = \lambda_t^{-1/2} e_t$ for a favored coordinate $t \le s$. In the bi-level covariance model (Definition 5) with parameters $(p, q, r)$, $p > 1$ and $0 \le r < 1$, the dimension is $d = n^p$, the $s = n^r$ favored coordinates have eigenvalue $a d / s$ and the others $(1 - a) d / (d - s)$, with $a = n^{-q}$. Compare the minimum-$\ell_2$-norm interpolator of the **real** responses for regression with the minimum-$\ell_2$-norm interpolator of the **binary** labels for classification. As $n \to \infty$, the regression risk $\mathcal{R}$ of the first and the classification risk $\mathcal{C}$ of the second converge in probability, over the training data, to: $(0, 0)$ for $0 \le q < 1 - r$; $(1, 0)$ for $1 - r < q < (1 - r) + (p - 1)/2$; and $(1, 1/2)$ for $(1 - r) + (p - 1)/2 < q \le p - r$. This statement concerns the binary-label interpolator; it is known to coincide with the SVM under the hypotheses of item 1.

## Depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Effective rank $R_k$](../eff-rank-large.md)
- [Benign overfitting of minimum-norm interpolation in linear regression](../benign-overfitting-of-minimum-norm-interpolation-in-linear-r.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Effective rank $R_k$](../eff-rank-large.md)
- [Benign overfitting of minimum-norm interpolation in linear regression](../benign-overfitting-of-minimum-norm-interpolation-in-linear-r.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Expansion

A complete expansion formalizes Theorems 11 and 13 of Muthukumar et al. (2021):

1. **Deterministic KKT equivalence lemma.** Prove that whenever $X$ has full row rank and every coordinate of $D_y (X X^\top)^{-1} y$ is strictly positive (where $D_y = \operatorname{diag}(y)$), $\hat{w}_{2,\mathrm{binary}} = X^\top (X X^\top)^{-1} y$ satisfies the primal and dual KKT conditions of hard-margin SVM, hence $\hat{w}_{\mathrm{SVM}} = \hat{w}_{2,\mathrm{binary}}$.
2. **Probabilistic support-vector proliferation (Theorem 11).** Bound the off-diagonal fluctuation of $(X X^\top)^{-1}$ for Gaussian designs under Condition (11) to prove positivity of all $n$ dual coordinates with probability at least $1 - 2 / n$.
3. **Bi-level classification vs. regression risk separation (Theorem 13).** Compute the survival and contamination terms of the real-response and binary-label interpolators under the $(p, q, r)$ bi-level covariance in the $1$-sparse model to establish $\mathcal{R} \to 1$ with $\mathcal{C} \to 0$ on $(1 - r) < q < (1 - r) + (p - 1) / 2$ (and $\mathcal{C} \to 1/2$ above that threshold).

## Sources

- V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai, *Classification vs regression in overparameterized regimes: does the loss function matter?*, Journal of Machine Learning Research 22(222) (2021), 1–69, Theorem 11 (conditions (11) and (12)) and Theorem 13. <https://jmlr.org/papers/v22/20-603.html>
