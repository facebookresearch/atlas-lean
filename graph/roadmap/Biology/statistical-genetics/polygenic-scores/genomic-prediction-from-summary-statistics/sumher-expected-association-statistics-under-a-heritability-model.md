# SumHer: expected association statistics under an annotation-based heritability model

**Setting.** Let $n, q, m, K$ be positive integers. Let $X$ (an $n \times m$ study genotype matrix) and $C$ (a $q \times m$ reference-panel matrix) be standardized: every column has sum $0$ and sum of squares equal to the number of rows. Write $r_{jl} = \frac{1}{n}\sum_i X_{ij}X_{il}$ and $c_{jl} = \frac{1}{q}\sum_i C_{ij}C_{il}$. On a probability space, let $\beta_1, \dots, \beta_m$ (effects) and $\varepsilon_1, \dots, \varepsilon_n$ (noise) be square-integrable random variables with mean $0$, $\mathbb{E}[\beta_k\beta_l] = \sigma_k^2\,[k = l]$, $\mathbb{E}[\varepsilon_i\varepsilon_{i'}] = \sigma_e^2\,[i = i']$ and $\mathbb{E}[\beta_k\varepsilon_i] = 0$. Put $y_i = \sum_k X_{ik}\beta_k + \varepsilon_i$, $\hat\beta_j = \frac{1}{n}\sum_i X_{ij}y_i$ and $\chi_j^2 = n\hat\beta_j^2$. For annotations $a_{jk}$ and parameters $\tau_1, \dots, \tau_K$, assume $\sigma_j^2 = a_{j1}\tau_1 + \dots + a_{jK}\tau_K$ for every $j$ and $\sigma_e^2 = 1 - \sum_j \sigma_j^2$. For sets $W_j \subseteq \{1, \dots, m\}$ and $t \in \mathbb{R}^K$, let

$$P_j(t) = 1 + n\sum_{l \in W_j} c_{jl}^2\,(a_{l1}t_1 + \dots + a_{lK}t_K),$$

and let $\delta$, $\rho_j$ and $\theta_j$ be real numbers with $|\sigma_e^2 - 1| \le \delta$, $\sum_{l \in W_j} |r_{jl}^2 - c_{jl}^2|\,\sigma_l^2 \le \rho_j$ and $\sum_{l \notin W_j} r_{jl}^2\,\sigma_l^2 \le \theta_j$ for every $j$.

**Statement.** For every SNP $j$:

1. $\mathbb{E}[\beta_j^2] = a_{j1}\tau_1 + \dots + a_{jK}\tau_K$;
2. $\mathbb{E}[\chi_j^2] = \sigma_e^2 + n\sum_l r_{jl}^2\,(a_{l1}\tau_1 + \dots + a_{lK}\tau_K)$;
3. $\bigl|\mathbb{E}[\chi_j^2] - P_j(\tau)\bigr| \le \delta + n(\rho_j + \theta_j)$;
4. for every $t \in \mathbb{R}^K$, $P_j(t) = 1 + n\sum_k t_k \sum_{l \in W_j} a_{lk}\,c_{jl}^2$.

Moreover, for any $\hat\tau \in \mathbb{R}^K$, the plug-in values $e_j = a_{j1}\hat\tau_1 + \dots + a_{jK}\hat\tau_K$ satisfy $\sum_j e_j = \sum_k \hat\tau_k \sum_j a_{jk}$.

## Remarks

The source's claims beyond the statement above. Zhang, Privé, Vilhjálmsson and Speed (2021), Methods, opening paragraphs: the test statistic of SNP $j$ in single-SNP analysis, a chi-squared statistic on 1 df, is taken to be $S_j = n r_j^2/(1 – r_j^2)$, with $r_j = \mathbf{X}_j\mathbf{Y}/n$ the correlation of SNP $j$ with the phenotype (which presumes an analysis by linear regression, though it stays approximately right when $S_j$ comes from logistic regression); and, as $\mathbf{X}_j$ and $\mathbf{Y}$ are standardized, SNP $j$ contributes the heritability $h_j^2 = \beta_j^2$. Methods, "Heritability models": the heritability model is $E[h_j^2] = a_{j1}\tau_1 + a_{j2}\tau_2 + \ldots + a_{jK}\tau_K$ (2), with SNP annotations $a_{jk}$ fixed in advance and parameters $\tau_k$ fitted to the data; in the one-parameter GCTA Model $E[h_j^2]$ is constant, the one-parameter LDAK-Thin Model and the 20-parameter GCTA-LDMS-I Model let $E[h_j^2]$ depend on MAF and on local linkage disequilibrium, and the 66-parameter BLD-LDAK Model and the 75-parameter Baseline LD Model let it depend on functional annotations, MAF and linkage disequilibrium; SumHer first computes, under the heritability model, the expectation $\mathrm{E}[S_j] \approx 1 + n\Sigma_l c_{jl}^2(a_{l1}\tau_1 + a_{l2}\tau_2 + \ldots + a_{lK}\tau_K)$ (3) of $S_j$, with $c_{jl}^2$ being the squared correlation of SNPs $j$ and $l$ in the reference panel and the sum runs over the SNPs close to SNP $j$ (for instance within 1 cM), and then estimates the $\tau_k$ by a regression of the $S_j$ on the $\mathrm{E}[S_j]$; and besides the $\tau_k$, SumHer reports $e_j$, its estimate of $\mathrm{E}[h_j^2]$, found by putting the estimated values of the $\tau_k$ into Eq. (2).

## Sources

- Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex traits from individual-level data or summary statistics", Nature Communications 12 (2021), 4192, Methods ("Heritability models", Equations (2) and (3)), <https://doi.org/10.1038/s41467-021-24485-y>, PMCID PMC8263809.
