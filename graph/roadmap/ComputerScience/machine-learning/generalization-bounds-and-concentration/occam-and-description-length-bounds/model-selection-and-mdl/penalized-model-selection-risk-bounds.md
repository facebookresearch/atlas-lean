# Barron-Birge-Massart risk bounds for model selection via penalization

In Gaussian regression, selecting among countably many linear models by penalized least squares with penalties at least $K(\sqrt{D_m} + \sqrt{2L_mD_m})^2\sigma^2/n$ for some $K > 1$ yields, under the summability and measurability assumptions below, an expected squared error at most a constant depending only on $K$ times the sum of the best bias-plus-penalty tradeoff and $\sigma^2\Sigma/n$, where $\Sigma = \sum_m e^{-L_mD_m}$.

Consider the Gaussian sequence (fixed-design regression) model $Y = s + \sigma\xi$ in $\mathbb{R}^n$ with $\xi \sim N(0, I_n)$, known $\sigma > 0$, the norm $\|v\|^2 = \frac1n\sum_i v_i^2$, and a nonempty countable family of linear subspaces $S_m$ of dimensions $D_m$ with weights $L_m \ge 0$ such that $\Sigma = \sum_{m}e^{-L_mD_m} < \infty$. Let $\hat s_m$ be the projection of $Y$ onto $S_m$, $s_m$ that of $s$, and $\hat m$ a measurable minimizer of $\|Y - \hat s_m\|^2 + \operatorname{pen}(m)$.

**Theorem (Barron-Birge-Massart; Gaussian case).** If for some $K > 1$

$$
\operatorname{pen}(m) \ge K\,\frac{\sigma^{2}}{n}\big(\sqrt{D_m} + \sqrt{2L_mD_m}\big)^{2} \quad \text{for all } m,
$$

then

$$
\mathbb{E}\|s - \hat s_{\hat m}\|^{2} \le C(K)\Big( \inf_{m}\big( \|s - s_m\|^{2} + \operatorname{pen}(m) \big) + \frac{\sigma^{2}\Sigma}{n} \Big),
$$

with $C(K)$ depending only on $K$. Analogous oracle inequalities for bounded regression and density estimation with entropy-controlled models are given in the general framework of the first source.

## Expansion

For each model, Gaussian concentration of the norm of the projected noise, $\Pr\big(\|\Pi_m\xi\| \ge \sqrt{D_m/n} + \sqrt{2x/n}\big) \le e^{-x}$, controls the fluctuation term; the noise term that is linear in the bias of the comparison model is bounded separately by a Gaussian tail. Choosing $x = L_mD_m + z$ and a union bound with the summable weights makes the control uniform over models with probability at least $1 - \Sigma e^{-z}$, and integrating over $z$ gives the expectation bound. A good expansion adds pages for Gaussian concentration of projected noise and the weighted union bound.

## Depends on

- [Nonuniform learnability and structural risk minimization](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/nonuniform-learnability-and-structural-risk-minimization.md)

## Proof depends on

- [Bousquet's concentration inequality for suprema of empirical processes](../../rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bousquet-talagrand-empirical-process-inequality.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- Andrew Barron, Lucien Birge, Pascal Massart, *Risk bounds for model selection via penalization*, Probability Theory and Related Fields 113(3) (1999), general oracle inequalities for penalized minimum contrast estimators (Theorem 1 and Section 3). <https://doi.org/10.1007/s004400050210>
- Lucien Birge, Pascal Massart, *Gaussian model selection*, Journal of the European Mathematical Society 3(3) (2001), Theorem 2 (oracle inequality with penalty K(sqrt(D) + sqrt(2LD))^2 sigma^2/n). <https://doi.org/10.1007/s100970100031>
