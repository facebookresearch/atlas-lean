# Local Rademacher complexity of kernel classes via eigenvalues

For the unit ball of an RKHS, the localized Rademacher complexity at radius $r$ is equivalent up to constants to $\sqrt{n^{-1}\sum_j \min(r, \lambda_j)}$, so fast rates for kernel methods are governed by eigenvalue decay.

Let $K$ be a bounded measurable kernel on $X$ with $\sup_x K(x,x) \le 1$, $\mu$ a probability measure on $X$, $\lambda_1 \ge \lambda_2 \ge \dots \ge 0$ the eigenvalues of the integral operator of $K$ on $L^2(\mu)$, $B_{\mathcal{H}}$ the unit ball of the RKHS, $X_1, \dots, X_n$ i.i.d. from $\mu$, and for $r > 0$

$$
R_n(r) = \mathbb{E} \sup_{f \in B_{\mathcal{H}},\ \mathbb{E}_\mu f^2 \le r} \Big| \frac{1}{n}\sum_{i=1}^{n} \varepsilon_i f(X_i) \Big| .
$$

**Theorem (Mendelson).** There are absolute constants $c, C > 0$ such that for every $r > 0$,

$$
R_n(r) \le C \Big( \frac{1}{n}\sum_{j \ge 1} \min(r, \lambda_j) \Big)^{1/2},
$$

and, if $\lambda_1 \ge 1/n$, for every $r \ge 1/n$ the reverse inequality $R_n(r) \ge c\,\big(\frac{1}{n}\sum_j \min(r, \lambda_j)\big)^{1/2}$ holds. Consequently the fixed point of $r \mapsto R_n(r)$, which controls excess risk of regularized kernel methods, is determined by the decay of the eigenvalues.

## Expansion

Expand $f = \sum_j a_j \sqrt{\lambda_j}\phi_j$ with $\sum a_j^2 \le 1$ and $\mathbb{E}f^2 = \sum_j \lambda_j a_j^2 \le r$; the localized class is contained in an ellipsoid with semi-axes $\sqrt{\min(r, \lambda_j)}$ up to a factor $\sqrt 2$, and the Rademacher average of an ellipsoid evaluated at sample points is bounded by Cauchy-Schwarz and $\mathbb{E}\big(\frac{1}{n}\sum_i\varepsilon_i\phi_j(X_i)\big)^2 = 1/n$. The lower bound uses that the ellipsoid contains a large-volume subset on which the sample behaves isometrically for $r \ge 1/n$. A good expansion adds pages for the ellipsoid representation of localized RKHS balls and the matching lower bound.

## Depends on

- [Empirical Rademacher complexity](../../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity.md)
- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)
- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bbm-localized-rademacher-fixed-point-bound.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Empirical Rademacher complexity](../../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity.md)

## Sources

- Shahar Mendelson, *On the performance of kernel classes*, Journal of Machine Learning Research 4 (2003), Theorems 2.1 and 3.3 (upper and lower bounds on localized complexities of kernel classes). [https://www.jmlr.org/papers/v4/mendelson03a.html](https://www.jmlr.org/papers/v4/mendelson03a.html)
