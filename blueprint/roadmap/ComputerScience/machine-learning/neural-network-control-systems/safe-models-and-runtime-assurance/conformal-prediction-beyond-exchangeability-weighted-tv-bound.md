# Non-exchangeable weighted conformal coverage bound via total variation

Under arbitrary distribution drift violating exchangeability, fixed-weight conformal prediction achieves coverage at least $1 - \alpha$ minus the weighted sum of total variation distances between the sample and its pairwise swaps with the test point.

Let $n \ge 1$, let $Z = (Z_1, \dots, Z_{n+1})$ be arbitrary random data points in $\mathcal{X} \times \mathcal{Y}$ (not necessarily exchangeable), and let $R(Z) = (R_1, \dots, R_{n+1}) \in \mathbb{R}^{n+1}$ be real-valued nonconformity scores computed by a fixed pretrained score function $s(X_i, Y_i)$ (split conformal setting). Fix deterministic weights $w_1, \dots, w_n \in [0, 1]$ and $w_{n+1} = 1$, and define normalized weights $\tilde{w}_i = w_i / (\sum_{j=1}^n w_j + 1)$ for $i \in \{1, \dots, n + 1\}$ (note $\sum_{j=1}^n w_j + 1 \ge 1 > 0$).

For $\alpha \in (0, 1)$, let $\hat{C}_n(X_{n+1})$ be the weighted conformal prediction set keeping all $y \in \mathcal{Y}$ whose score $s(X_{n+1}, y)$ is at most the $(1 - \alpha)$-quantile $Q_{1 - \alpha}\!\left(\sum_{i=1}^n \tilde{w}_i \delta_{R_i} + \tilde{w}_{n+1} \delta_{+\infty}\right)$. For each $i \in \{1, \dots, n\}$, let $Z^{(i)}$ denote the vector obtained by swapping $Z_i$ and $Z_{n+1}$.

Then (Barber, Candès, Ramdas, and Tibshirani, Ann. Stat. 2023, Theorem 2):

$$
\Pr\bigl(Y_{n+1} \in \hat{C}_n(X_{n+1})\bigr) \ge 1 - \alpha - \sum_{i=1}^{n} \tilde{w}_i\, d_{\mathrm{TV}}\bigl(R(Z),\, R(Z^{(i)})\bigr),
$$

where $d_{\mathrm{TV}}(P, Q) = \sup_A |P(A) - Q(A)|$. When $Z$ is exchangeable, every $d_{\mathrm{TV}}(R(Z), R(Z^{(i)})) = 0$ and the exact finite-sample $1 - \alpha$ guarantee is recovered.

## Depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)
- [Weighted split conformal coverage under covariate shift](../../../../Probability/hypothesis-testing/conformal-prediction-under-covariate-shift/le-measure-score-le-weighted-quantile.md)

## Proof depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)
- [Weighted split conformal coverage under covariate shift](../../../../Probability/hypothesis-testing/conformal-prediction-under-covariate-shift/le-measure-score-le-weighted-quantile.md)

## Sources

- R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, *Conformal prediction beyond exchangeability*, The Annals of Statistics 51(2) (2023), 816–845, Theorem 2. <https://doi.org/10.1214/23-AOS2276>
