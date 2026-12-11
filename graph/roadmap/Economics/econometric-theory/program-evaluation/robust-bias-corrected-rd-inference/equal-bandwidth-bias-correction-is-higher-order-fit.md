# With equal bandwidths, bias correction by one order higher is the higher-order local polynomial estimator

In the setting of [local polynomial estimators at a regression-discontinuity cutoff](local-polynomial-rd-estimators.md), fix data $(Y_i, X_i)_{i \le n}$, a bandwidth $h > 0$ and an order $p \ge 0$, and put $q = p + 1$. Suppose the matrices $\sum_i \mathbf 1(X_i \ge 0) K_h(X_i)\, r_q(X_i) r_q(X_i)'$ and $\sum_i \mathbf 1(X_i < 0) K_h(X_i)\, r_q(X_i) r_q(X_i)'$ are invertible.

**Theorem.** All the estimators below are well defined, and

$$
\hat\tau^{\mathrm{bc}}_{0,p,p+1}(h, h) = \hat\tau_{0,p+1}(h).
$$

In particular, for $p = 1$, the bias-corrected local-linear sharp RD estimator with pilot bandwidth equal to the main bandwidth is the local-quadratic sharp RD estimator, $\hat\tau^{\mathrm{bc}}_{\mathrm{SRD}}(h, h) = \hat\tau_{0,2}(h)$.

**Proof.** Consider the right side; the left side is identical with $\mathbf 1(X_i < 0)$ in place of $\mathbf 1(X_i \ge 0)$. Write $w_i = \mathbf 1(X_i \ge 0) K_h(X_i) \ge 0$ and, for an order $m$, $G_m = \sum_i w_i\, r_m(X_i) r_m(X_i)'$, which is positive semidefinite. The objective $\beta \mapsto \sum_i w_i (Y_i - r_m(X_i)'\beta)^2$ is a quadratic function with Hessian $2 G_m$; when $G_m$ is invertible it is positive definite, so the objective is strictly convex and its unique minimizer is the solution of the normal equations $G_m \beta = \sum_i w_i\, r_m(X_i) Y_i$, where its gradient vanishes.

$G_q$ is invertible by hypothesis, hence positive definite, and $G_p$, the leading $(p + 1) \times (p + 1)$ principal submatrix of $G_q$, is positive definite too. So $\hat\beta_{+,p}(h) = G_p^{-1} b$ and $\hat\beta_{+,q}(h)$ are uniquely defined, where $b = \sum_i w_i\, r_p(X_i) Y_i$. Write $\hat\beta_{+,q}(h) = (\gamma', c)'$ with $\gamma \in \mathbb R^{p+1}$ and $c = e_{p+1}' \hat\beta_{+,q}(h)$, the coefficient of $x^{q}$, and put $a = \sum_i w_i\, r_p(X_i) X_i^q$. The first $p + 1$ rows of the normal equations for order $q$ read $G_p \gamma + a c = b$, hence

$$
\gamma = \hat\beta_{+,p}(h) - G_p^{-1} a\, c, \qquad \hat\mu_{+,q}(h) = e_0'\gamma = \hat\mu_{+,p}(h) - c\, e_0' G_p^{-1} a.
$$

Now relate $e_0' G_p^{-1} a$ to the bias constant. Let $D = \mathrm{diag}(1, h^{-1}, \dots, h^{-p})$, so that $r_p(x / h) = D\, r_p(x)$. Then

$$
\Gamma_{+,p}(h) = \frac1n \sum_i w_i\, r_p(X_i / h) r_p(X_i / h)' = \frac1n D G_p D,
$$

which is invertible, and

$$
\vartheta_{+,p,q}(h) = \frac1n \sum_i w_i\, r_p(X_i / h) (X_i / h)^q = \frac1n h^{-q} D a.
$$

Hence

$$
\Gamma_{+,p}(h)^{-1} \vartheta_{+,p,q}(h) = h^{-q} D^{-1} G_p^{-1} a, \qquad B_{+,0,p,p+1}(h) = e_0' \Gamma_{+,p}(h)^{-1} \vartheta_{+,p,q}(h) = h^{-q} e_0' G_p^{-1} a,
$$

because the first entry of $D^{-1} v$ is the first entry of $v$. Therefore

$$
\hat\mu_{+,q}(h) = \hat\mu_{+,p}(h) - h^{p+1} \bigl(e_{p+1}' \hat\beta_{+,q}(h)\bigr) B_{+,0,p,p+1}(h),
$$

and the same identity holds on the left side. Subtracting the left-side identity from the right-side one gives

$$
\hat\tau_{0,q}(h) = \hat\tau_{0,p}(h) - h^{p+1} \bigl[ (e_{p+1}' \hat\beta_{+,q}(h)) B_{+,0,p,p+1}(h) - (e_{p+1}' \hat\beta_{-,q}(h)) B_{-,0,p,p+1}(h) \bigr],
$$

which is $\hat\tau^{\mathrm{bc}}_{0,p,p+1}(h, h)$.

The source states the special case $h_n = b_n$ of its Theorem 1 in Remark 7, says that it holds for any polynomial order, and gives the proof in its Supplemental Material, which was not read; the proof above is written here. The page states the case $\nu = 0$ with the invertibility hypotheses that make every estimator well defined; the source also notes that the variances coincide, which follows because the two estimators are the same random variable.

## Depends on

- [Local polynomial estimators at a regression-discontinuity cutoff](local-polynomial-rd-estimators.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof uses the normal equations of weighted least squares and block multiplication of matrices, both written out on the page.

## Sources

- S. Calonico, M. D. Cattaneo and R. Titiunik, "Robust nonparametric confidence intervals for regression-discontinuity designs", *Econometrica* 82(6):2295–2326, 2014, <https://doi.org/10.3982/ECTA11757>: Section 2.1, Remark 7; Appendix A.1–A.2 for the notation.
