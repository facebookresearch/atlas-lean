# Irrepresentable condition and model selection consistency of the Lasso

The Lasso selects the true signed support consistently essentially iff the irrepresentable condition holds: the irrelevant covariates must be well approximated by the relevant ones with coefficients of $\ell_\infty$ norm below one.

Let $Y_n = X_n\beta^n + \varepsilon_n$ with $X_n \in \mathbb{R}^{n \times p_n}$, $\beta^n = (\beta^n_{(1)}, \beta^n_{(2)})$ with $\beta^n_{(1)} \in \mathbb{R}^{q_n}$ nonzero and $\beta^n_{(2)} = 0$, $C^n = X_n^\top X_n/n$ partitioned as $C^n_{11}, C^n_{21}$, a fixed (nonrandom) design, noise $\varepsilon_n$ with i.i.d. mean-zero coordinates, and the Lasso $\hat\beta^n(\lambda) = \arg\min_\beta\|Y_n - X_n\beta\|_2^2 + \lambda\|\beta\|_1$. The strong irrepresentable condition holds if for some $\eta > 0$, $\big|C^n_{21}(C^n_{11})^{-1}\operatorname{sign}(\beta^n_{(1)})\big| \le \mathbf{1} - \eta$ entrywise; the weak one requires $< \mathbf{1}$ entrywise.

**Theorem (Zhao-Yu).** (i) Fixed $p, q$ and $\beta^n = \beta$: assume finite noise variance, $C^n \to C$ positive definite and $\max_i x_i^\top x_i/n \to 0$. If the strong irrepresentable condition holds, $\lambda_n/n \to 0$ and $\lambda_n/\sqrt n \to \infty$, then $\Pr(\operatorname{sign}\hat\beta^n(\lambda_n) = \operatorname{sign}\beta) \to 1$; conversely, general sign consistency implies the weak irrepresentable condition for all large $n$. (ii) Growing dimension: assume $\mathbb{E}\varepsilon_i^{2k} < \infty$ for an integer $k \ge 1$, $\frac1n\|X_{\cdot j}\|_2^2 \le M_1$ for all $j$, $\alpha^\top C^n_{11}\alpha \ge M_2$ for unit $\alpha$, $q_n = O(n^{c_1})$ and $n^{(1-c_2)/2}\min_{j \le q_n}|\beta^n_j| \ge M_3$ with $0 \le c_1 < c_2 \le 1$, and the strong irrepresentable condition. If $\lambda_n/\sqrt n = o(n^{(c_2 - c_1)/2})$ and $p_n n^{k}/\lambda_n^{2k} \to 0$, then

$$
\Pr\big(\operatorname{sign}\hat\beta^n(\lambda_n) = \operatorname{sign}\beta^n\big) \ge 1 - O\Big(\frac{p_n n^{k}}{\lambda_n^{2k}}\Big) \to 1 .
$$

(iii) Gaussian case: assume i.i.d. $N(0, \sigma^2)$ noise, the design and signal conditions of (ii) (column bound $M_1$, eigenvalue bound $M_2$, $q_n = O(n^{c_1})$, beta-min with $c_2$) and the strong irrepresentable condition, but in place of the moment and polynomial-growth conditions assume $p_n = O(e^{n^{c_3}})$ for some $0 \le c_3 < c_2 - c_1$. Then for $\lambda_n \propto n^{(1+c_4)/2}$ with $c_3 < c_4 < c_2 - c_1$, the failure probability is $o(e^{-n^{c_3}})$.

## Expansion

Sign consistency is equivalent to the existence of a solution of the KKT system with the correct signs on $S$ and strict dual feasibility on $S^c$; substituting $\hat\beta_S = \beta_S + C_{11}^{-1}(X_S^\top\varepsilon/n - \frac{\lambda}{2n}\operatorname{sign}\beta_S)$ shows that dual feasibility off $S$ reduces to the irrepresentable condition plus a noise term controlled by Gaussian tails. A good expansion adds pages for the Lasso KKT conditions and the noise tail bounds in the high-dimensional regime.

## Depends on

- [Lagrangian Lasso objective](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md)
- [Soft thresholding solves the one-dimensional lasso](../../../supervised-learning/least-squares-ridge-and-lasso-regression/soft-threshold-le.md)

## Proof depends on

- [Basic inequality for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-basic-inequality.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- Peng Zhao, Bin Yu, *On model selection consistency of Lasso*, Journal of Machine Learning Research 7 (2006), Theorems 1-4 (sign consistency of the Lasso under irrepresentable conditions). [https://www.jmlr.org/papers/v7/zhao06a.html](https://www.jmlr.org/papers/v7/zhao06a.html)
