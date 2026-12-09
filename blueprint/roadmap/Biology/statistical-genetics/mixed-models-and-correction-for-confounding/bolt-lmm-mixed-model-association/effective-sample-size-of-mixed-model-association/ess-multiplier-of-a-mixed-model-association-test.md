# Effective sample size multiplier of a mixed-model association test

Let $V$ be a positive definite $N\times N$ matrix, $N \ge 1$, and $w\in\mathbb{R}^N$, $w\neq 0$. Write $q=w^\top V^{-1}w$, $v$ for the GLS sampling variance and $v_{LR}$ for the sampling variance with identity covariance. Then $q>0$ and $v=1/q>0$. For every $y$, the GLS estimate is $\hat\beta=w^\top V^{-1}y/q$ and $s_{\mathrm{LMM}}=\hat\beta^2/v$.

If $Y\sim\mathcal N(\beta w,V)$, then $\operatorname{var}\hat\beta=v$, and $s_{\mathrm{LMM}}$ has the noncentral $\chi^2_1$ law with noncentrality $\beta^2/v=\beta^2q$ (the central $\chi^2_1$ law when $\beta=0$). For $0<\alpha<1$ and $c$ with $F_{\chi^2_1}(c)=1-\alpha$, $P(s_{\mathrm{LMM}}>c)=1-F_{\chi^2_1(\beta^2/v)}(c)$, which equals $\alpha$ when $\beta=0$. If $Y_{LR}\sim\mathcal N(\beta w,I)$, the least-squares estimate has variance $v_{LR}$, and $v_{LR}=1/(w^\top w)$.

The ESS multiplier $\gamma=v_{LR}/v$ equals the ratio of the two noncentralities for $\beta\neq0$; $\gamma=q/(w^\top w)$, $\mathrm{ESS}=N\gamma=Nq/(w^\top w)$, and the benchmark multiplier is $q/N$. If $w^\top w=N$, then $v_{LR}=1/N$, $\gamma=q/N$ and $\mathrm{ESS}=q$. If $\varepsilon\ge0$ and $|Nv_{LR}-1|\le\varepsilon$, then $|\gamma-q/N|\le\varepsilon\,q/N$.

If $W$ has square-integrable, mean-zero coordinates with covariance $S$, then $E[W^\top AW]=\operatorname{tr}(AS)$ for every $A$, and the benchmark multiplier of $W$ has mean $\operatorname{tr}(V^{-1}S)/N$. If $V=\sigma_g^2G+\sigma_r^2I$ with $G$ symmetric with eigenvalues $\lambda_i$, then $\operatorname{tr}(V^{-1})/N=N^{-1}\sum_i(\sigma_g^2\lambda_i+\sigma_r^2)^{-1}$. If $V=\sigma_a^2K+\sigma_r^2I$ with $K$ positive semidefinite with eigenvalues $\lambda_i$, then $\operatorname{tr}(V^{-1}K)/N=N^{-1}\sum_i\lambda_i/(\sigma_a^2\lambda_i+\sigma_r^2)$, which equals $N^{-1}\sum_i(\sigma_a^2+\sigma_r^2/\lambda_i)^{-1}$ when every $\lambda_i\neq0$.

## Remarks

The source's claims beyond the statement above.

- Methods, for a standardized trait $y$ and a genotype "standardized so that $w^T w = N$, and assuming $\sigma_r^2 \approx 1$", Eq. (6): "$\operatorname{var}(\hat\beta_{LR}) = \frac{\sigma_r^2}{w^T w} \approx \frac{1}{N}$".
- Methods, Eq. (17): "Plugging the variances defined in Equations 3 and 6 into the ratio and approximating $\operatorname{var}(\hat\beta_{LR})$ with $1/N$, we define the ESS multiplier as: $\gamma_\beta = \frac{NCP_{\beta,\mathrm{LMM}}}{NCP_{\beta,LR}} = \frac{\beta^2/\operatorname{var}(\hat\beta_{\mathrm{LMM}})}{\beta^2/\operatorname{var}(\hat\beta_{LR})} \approx \frac{w^T \Sigma_y^{-1} w}{N}$", and "the effective sample is defined as $\mathrm{ESS} = N\gamma_\beta \approx w^T \Sigma_y^{-1} w$."
- Methods, Eqs. (22) and (24), as printed: "$E(X^T A X) = tr(A\Sigma) + \mu^T \Sigma \mu$", and "Because the variables $w$ and $v$ are standardized, we obtain the following approximations: $w^T \Sigma_y^{-1} w \approx E(w^T \Sigma_y^{-1} w) = tr(\Sigma_y^{-1} \Sigma_w)$".
- Results, Eqs. (27), (28) and (30): "$\gamma_\beta \approx tr(\Sigma_y^{-1} \Sigma_w)/N$", "$\gamma_\beta(\text{Families}) \approx tr((\sigma_a^2 K + \sigma_r^2 I)^{-1} K)/N = \sum_{i=1}^N (\sigma_a^2 + \sigma_r^2 (\lambda_i^K)^{-1})^{-1}/N$" and "$\gamma_\beta(\text{Unrelated + GRM}) \approx tr((\sigma_g^2 G + \sigma_r^2 I)^{-1})/N = \sum_{i=1}^N (\sigma_g^2 \lambda_i^G + \sigma_r^2)^{-1}/N$".

## Sources

- A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh, P. Kraft and H. Aschard, "Estimating the effective sample size in association studies of quantitative traits", *G3: Genes, Genomes, Genetics* (2021), jkab057, Methods Eqs. (1)–(4), (15)–(17), (22)–(25) and Results Eqs. (26)–(30), <https://doi.org/10.1093/g3journal/jkab057> (PMC8495748).
