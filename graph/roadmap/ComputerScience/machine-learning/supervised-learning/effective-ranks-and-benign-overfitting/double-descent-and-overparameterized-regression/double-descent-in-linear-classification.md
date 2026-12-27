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
- [A positive dual certificate for hard-margin SVM interpolation](hard-margin-svm-interpolation-kkt.md)
- [A uniform sign bound for a perturbed scalar Gram matrix](inverse-gram-uniform-sign-bound.md)
- [Squared prediction error for a one-sparse Gaussian signal](one-sparse-gaussian-regression-risk.md)
- [Sign disagreement probability for a one-sparse Gaussian signal](one-sparse-gaussian-classification-risk.md)

## Expansion

1. **Deterministic equivalence.** The [KKT criterion](hard-margin-svm-interpolation-kkt.md) gives equality of the hard-margin SVM and the minimum-norm binary-label interpolator when all signed inverse-Gram coordinates are positive.
2. **Support-vector proliferation (Theorem 11).** Under condition (11), establish the Gaussian Gram-matrix concentration from Lemma 20, including the sample-size range of the stated probability guarantee. The [uniform sign bound](inverse-gram-uniform-sign-bound.md) converts the operator-norm and minimum-eigenvalue estimates into strict positivity for all coordinates and all label vectors at once. Under condition (12), separately justify the inverse-Wishart quadratic-form bounds and the positivity argument for a fixed label vector independent of the features.
3. **Bi-level risk separation (Theorem 13).** The [squared-loss identity](one-sparse-gaussian-regression-risk.md) and [classification-error identity](one-sparse-gaussian-classification-risk.md) reduce the risks to survival and contamination. Establish and specialize the Appendix D bounds as in Appendix E, for both the real-response and binary-label interpolators in the one-sparse bi-level model. Derive convergence in probability to $(0,0)$ below $1-r$, to $(1,0)$ between $1-r$ and $(1-r)+(p-1)/2$, and to $(1,1/2)$ above the second threshold through $q=p-r$. The stated endpoint $q=0$ requires separate justification: the displayed covariance has zero variance outside the favored block there, and Definition 5 excludes that endpoint. Neither threshold equality is asserted.

## Sources

- V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai, *Classification vs regression in overparameterized regimes: does the loss function matter?*, Journal of Machine Learning Research 22(222) (2021), 1–69, Theorem 11 (conditions (11) and (12)) and Theorem 13. <https://jmlr.org/papers/v22/20-603.html>
