# Relative accuracy of a polygenic score across ancestries

Let a polygenic score (PGS) be built from $M_T$ genome-wide significant SNPs whose genotypes are uncorrelated, weighted by their marginal effects in population $1$, and let a trait have $M_C$ causal variants. For $l \in \{1,2\}$ write $p_{k,l}$ for the minor-allele frequency of PGS-SNP $k$ in population $l$, $r_{jk,l}$ for the LD correlation between causal variant $j$ and PGS-SNP $k$ in population $l$, $h_l^2$ for the trait heritability in population $l$, and $\rho_b$ for the correlation of causal effects between the populations. Let $R_l^2$ be the squared correlation between the PGS and the trait in a target sample of ancestry $l$.

**Assumptions.** The trait is additive, $y_l = \sum_{j=1}^{M_C}\beta_{j,l}\,(x_{j,l} - 2p^{(c)}_{j,l})/\sqrt{2p^{(c)}_{j,l}(1-p^{(c)}_{j,l})} + e_l$, with $x_{j,l}$ the minor-allele count and $p^{(c)}_{j,l}$ the minor-allele frequency of causal variant $j$ in population $l$, and $e_l$ a non-genetic residual. The $M_C$ causal variants are shared between the populations (an ancestry-specific variant is one whose effect is zero in the other population). The residual $e_l$ has variance $1 - h_l^2$ and is uncorrelated with every genotype, so that, in expectation over the causal effects, the genetic variance in population $l$ is $h_l^2$ and the phenotypic variance is $1$. Effects per standardized genotype are independent across variants and bivariate normal,

$$\begin{pmatrix}\beta_{j,1}\\ \beta_{j,2}\end{pmatrix} \sim \mathcal{N}\!\left(\begin{pmatrix}0\\ 0\end{pmatrix},\ \frac{1}{M_C}\begin{pmatrix}h_1^2 & \rho_b h_1h_2\\ \rho_b h_1h_2 & h_2^2\end{pmatrix}\right),$$

so each causal variant explains the same expected variance whatever its allele frequency. The PGS uses the same weights in both populations: at each PGS-SNP, the marginal regression coefficient of the trait on its minor-allele count in population $1$, without estimation noise. Write $C_l$ for the expectation over the causal effects of $\operatorname{cov}(\mathrm{PGS}_l, y_l)$, computed with the effects held fixed. Under these assumptions:

1. for every draw of the causal effects with $\operatorname{var}(y_1) = \operatorname{var}(y_2) = 1$, $\operatorname{var}(\mathrm{PGS}_1) > 0$, $\operatorname{var}(\mathrm{PGS}_2) > 0$ and $\operatorname{cov}(\mathrm{PGS}_1, y_1) \ne 0$,

$$\frac{R_2^2}{R_1^2} = \left(\frac{\operatorname{cov}(\mathrm{PGS}_2, y_2)}{\operatorname{cov}(\mathrm{PGS}_1, y_1)}\right)^2 \times \frac{\operatorname{var}(\mathrm{PGS}_1)}{\operatorname{var}(\mathrm{PGS}_2)} ;$$

2. the ratio of the expected PGS–trait covariances is

$$\frac{C_2}{C_1} = \rho_b\,\frac{h_2}{h_1} \times \frac{\sum_{k=1}^{M_T}\sqrt{\dfrac{p_{k,2}(1-p_{k,2})}{p_{k,1}(1-p_{k,1})}}\,\Bigl[\sum_{j=1}^{M_C} r_{jk,1}\, r_{jk,2}\Bigr]}{\sum_{k=1}^{M_T}\Bigl(\sum_{j=1}^{M_C} r_{jk,1}^2\Bigr)} .$$

## Remarks

The source's claims beyond the statement above. Wang et al., main text, section "Expected relative accuracy of PGS in ancestry divergent populations", Eq. (1): "focusing on the ratio $R_2^2/R_1^2$ overcomes this limitation and therefore allows us to derive the approximate closed-form formula shown below in Eq. (1)":

$$R_2^2/R_1^2 \approx \frac{\rho_b^2 h_2^2}{h_1^2} \times \left(\frac{\sum_{k=1}^{M_T}\sqrt{\dfrac{p_{k,2}(1-p_{k,2})}{p_{k,1}(1-p_{k,1})}}\,\Bigl[\sum_{j=1}^{M_C} r_{jk,1} r_{jk,2}\Bigr]}{\sum_{k=1}^{M_T}\sum_{j=1}^{M_C} r_{jk,1}^2}\right)^2 \times \frac{\operatorname{var}(\mathrm{PGS}_1)}{\operatorname{var}(\mathrm{PGS}_2)}$$

Supplementary Note 1, Eq. (11): "We finally, approximate $\operatorname{cov}(y_2, \hat y_2)/\operatorname{cov}(y_1, \hat y_1)$ with its expectation as"

$$\frac{\operatorname{cov}(y_2, \hat y_2)}{\operatorname{cov}(y_1, \hat y_1)} \approx \mathbb{E}\left(\frac{\operatorname{cov}(y_2, \hat y_2)}{\operatorname{cov}(y_1, \hat y_1)}\right) \approx \frac{\mathbb{E}\bigl(\mathbb{E}[\operatorname{cov}(\hat y_2, y_2 \mid \boldsymbol{\beta})]\bigr)}{\mathbb{E}\bigl(\mathbb{E}[\operatorname{cov}(\hat y_1, y_1 \mid \boldsymbol{\beta})]\bigr)} .$$

## Proof sketch

Write $R_l^2 = \operatorname{cov}(\mathrm{PGS}_l, y_l)^2 / (\operatorname{var}(\mathrm{PGS}_l)\operatorname{var}(y_l))$. Item 1 is the definition of $R_l^2$ with unit trait variances. The PGS weights are the same in both populations. Taking expectations over the independent normal effects, the covariance of the score with the genetic value is a sum over PGS-SNPs of the estimated weight times the causal effects tagged through LD. On the standardized scale, moving from population $1$ to population $2$ rescales each SNP by the ratio of genotype standard deviations, which is the square-root MAF factor, and replaces the tagging $\sum_j r_{jk,1}^2$ by $\sum_j r_{jk,1}r_{jk,2}$. Correlated rather than identical causal effects contribute $\rho_b$, and the heritabilities contribute $h_2/h_1$ through the effect covariances $\mathbb{E}[\beta_{j,1}\beta_{j,l}]$. With identical populations every factor is $1$.

## Sources

- Y. Wang, J. Guo, G. Ni, J. Yang, P. M. Visscher, L. Yengo, *Theoretical and empirical quantification of the accuracy of polygenic scores in ancestry divergent populations*, Nature Communications 11 (2020), 3865, <https://doi.org/10.1038/s41467-020-17719-y>, PMCID PMC7395791. Eq. (1); candidate-causal-variant approximation Eq. (2); model, assumptions and derivation in Supplementary Note 1 (Eqs. (1)–(5)).
