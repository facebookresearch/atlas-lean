# REGENIE: stacked block ridge regression and LOCO association testing

**Model.** For $N$ individuals with trait $y$, covariates $X$ ($N\times C$, full rank) and standardized genotypes $G_S$ ($N\times M$), the infinitesimal whole-genome regression is

$$y = X\alpha + G_S\beta + \epsilon, \qquad \beta \sim \mathrm{MVN}(0,\sigma_g^2I_M), \qquad \epsilon \sim \mathrm{MVN}(0,\sigma_e^2I_N),$$

equivalently $y = X\alpha + g + \epsilon$ with $g \sim \mathrm{MVN}(0,\sigma_a^2K)$, $K = G_SG_S^\top/M$, $\sigma_a^2 = M\sigma_g^2$. Covariates are projected out with $P_X = I_N - X(X^\top X)^{-1}X^\top$: $\tilde y = P_Xy$, $\tilde G = P_XG_S$, both rescaled to unit variance.

**Step 1, level 0 (within blocks).** Split $\tilde G$ into blocks $\tilde G_i$ of consecutive SNPs. For a grid $\lambda \in \Lambda = \{\lambda_1,\dots,\lambda_R\}$, with $\lambda = M(1-h_g^2)/h_g^2$ for $R$ evenly spaced SNP-heritabilities $h_g^2 \in [0.01, 0.99]$, compute the ridge fits

$$\hat\gamma_\lambda = \arg\min_\gamma\{\|\tilde y - \tilde G_i\gamma\|_2^2 + \lambda\|\gamma\|_2^2\} = (\tilde G_i^\top\tilde G_i + \lambda I)^{-1}\tilde G_i^\top\tilde y,$$

which is the MAP estimate in the working model $\tilde y = \tilde G_i\gamma + \varepsilon$ with unit error variance, $\varepsilon_n \overset{\text{iid}}{\sim} N(0,1)$ (Supp. Eq. 11), and prior $\gamma_j \overset{\text{iid}}{\sim} N(0,1/\lambda)$ (Supp. Eq. 13); with error variance $\sigma^2$ the same prior would give the MAP with penalty $\sigma^2\lambda$ instead. Keep the block predictors $W_i = (\tilde G_i\hat\gamma_{\lambda_1},\dots,\tilde G_i\hat\gamma_{\lambda_R})$. Stack $W = (W_1,\dots,W_B)$, an $N \times BR$ matrix with $BR \ll M$. These full-data fits define the level-0 predictors; level 1 and the LOCO predictions below use their out-of-fold versions.

**Step 1, level 1 (stacking).** Split the individuals into $F$ folds (the source's $K$; renamed here to avoid a clash with the kinship matrix); $(\cdot)_{(k)}$ denotes fold $k$ and $(\cdot)_{(-k)}$ the data without it. The level-0 ridge fits are refitted on $\tilde y_{(-k)}, \tilde G_{i(-k)}$ and applied to fold $k$, giving out-of-sample block predictors $W^*_{i(k)}$ (Supp. Eqs. 20–22); let $W^*$ be the $N\times BR$ matrix of these out-of-fold predictors, with unit-variance columns. For $\omega = BR(1-h_g^2)/h_g^2$ over a grid, fit on the remaining folds

$$\hat\eta_{\omega(-k)} = \big(W^{*\top}_{(-k)}W^*_{(-k)} + \omega I_{BR}\big)^{-1}W^{*\top}_{(-k)}\tilde y_{(-k)}, \qquad \hat y_{(k)} = W^*_{(k)}\hat\eta_{\omega(-k)}$$

(Supp. Eqs. 23–24), and choose $\omega^\star$ minimizing $\frac1N\sum_{k=1}^F\|\tilde y_{(k)} - \hat y_{(k)}\|_2^2$ (Supp. Eq. 25). The polygenic prediction $\hat y^*$ is formed fold by fold from these out-of-fold fits at $\omega^\star$, not from a single fit to all $N$ individuals. For each chromosome, the leave-one-chromosome-out (LOCO) prediction for individuals in fold $k$ is $\hat y^*_{(k),\mathrm{LOCO}} = W^*_{(k)}\hat\eta^{\mathrm{LOCO}}_{\omega^\star(-k)}$, where $\hat\eta^{\mathrm{LOCO}}_{\omega^\star(-k)}$ is $\hat\eta_{\omega^\star(-k)}$ with the entries for blocks on that chromosome set to $0$ (Supp. Methods, LOCO predictions); stacking these over $k$ gives $\hat y^*_{\mathrm{LOCO}}$. This is an approximate LOCO scheme: the tested chromosome's SNPs are not removed before blocking.

**Step 2 (association).** For a variant $g$ with $\tilde g = P_Xg$ and $\tilde y_{\mathrm{resid,LOCO}} = \tilde y - \hat y^*_{\mathrm{LOCO}}$, fit $\tilde y_{\mathrm{resid,LOCO}} = \tilde g\beta + \tilde\epsilon$ and use the score statistic

$$T_{\mathrm{linear}} = \frac{\tilde g^\top\tilde y_{\mathrm{resid,LOCO}}}{\hat\sigma_e\,(\tilde g^\top\tilde g)^{1/2}}, \qquad \hat\sigma_e^2 = \frac{\|\tilde y_{\mathrm{resid,LOCO}}\|_2^2}{N-C},$$

compared with $N(0,1)$ (with $N-C\approx N$ in practice), treating the polygenic prediction as fixed. For binary traits, level 1 is a logistic ridge regression and Step 2 is a logistic score test with the LOCO prediction as an offset, with Firth-penalized likelihood ratio or saddle-point corrections for rare or unbalanced cases.

## Expansion

Ridge regression on a block is the Gaussian-prior posterior mode (with unit error variance), so a grid of $\lambda$ spans plausible per-block architectures; stacking learns how much of each block-level fit to trust. Removing the tested chromosome's blocks from the polygenic predictor avoids proximal contamination: if the tested SNP (or SNPs in LD with it) contributed to $\hat y^*$, the residual would absorb part of its effect and deflate the statistic.

Statement prerequisites:

- [Proximal contamination](../proximal-contamination-in-mixed-model-associatio/mm-chi-sq-add-smul-vec-mul-vec.md)

## Sources

- Joelle S. Mbatchou, Leland Barnard and Joshua Backman, "Computationally efficient whole-genome regression for quantitative and binary traits", Nature Genetics (2021), <https://doi.org/10.1038/s41588-021-00870-7>. bioRxiv 10.1101/2020.06.19.162354. Methods, Eqs. (1)–(7); Supplementary Methods, Eqs. (11)–(25) and (27)–(34).
