# LD correction of the cross-population genetic correlation

**Model.** In population $k \in \{1, 2\}$ let $X_{A,k}$ be the $N_k \times M$ matrix of mean-centred genotypes at all $M$ SNPs and $X_{G,k}$ its columns at a fixed set of $M_G$ genotyped SNPs. Under the additive infinitesimal model $Y_k = X_{A,k} b_k + e_{b,k}$, with causal effects $b_k \sim N(0, \sigma_k^2 I_M)$ and $\mathbb{E}[b_1 b_2^\top] = \rho_b \sigma_1 \sigma_2 I_M$, the joint-fit effects at genotyped SNPs are the large-sample regression coefficients

$$g_k = \lim_{N_k \to \infty} (X_{G,k}^\top X_{G,k})^{-1} X_{G,k}^\top Y_k = S^{(k)\,-1}_{GG} S^{(k)}_{GA}\, b_k,$$

where $S^{(k)}$ is the SNP covariance matrix in population $k$, partitioned into genotyped ($G$) and all ($A$) SNPs, with $S^{(k)}_{GG}$ invertible. Write $M_k = S^{(k)\,-1}_{GG} S^{(k)}_{GA}$, an $M_G \times M$ matrix, so that $g_k = M_k b_k$. Define the genetic correlation at causal SNPs $\rho_b$ as above and at genotyped SNPs

$$\rho_g = \frac{\mathbb{E}[g_1^\top g_2]}{\sqrt{\mathbb{E}[g_1^\top g_1]\,\mathbb{E}[g_2^\top g_2]}}.$$

**Theorem.** With

$$\tau(S_1, S_2) = \frac{\mathrm{tr}(S_1 S_2^\top)}{\sqrt{\mathrm{tr}(S_1 S_1^\top)\, \mathrm{tr}(S_2 S_2^\top)}},$$

the page assumes, for this relation, that $g_1$ and $g_2$ have isotropic covariances: $\mathbb{E}[g_k g_k^\top] = \sigma_{g,k}^2 I_{M_G}$ for $k = 1, 2$ and $\mathbb{E}[g_1 g_2^\top] = \rho_g \sigma_{g,1} \sigma_{g,2} I_{M_G}$. Then

$$\rho_g\, \tau(S^{(1)}_{GG}, S^{(2)}_{GG}) = \rho_b\, \tau(S^{(1)}_{GA}, S^{(2)}_{GA})$$

(Galinsky et al. 2019, Materials and Methods, "Estimating $\rho_g/\rho_b$", the display that follows the combination of the preceding equations).

## Remarks

**The source's claims beyond the statement above.** K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al. (2019), Materials and Methods, "Estimating $\rho_g/\rho_b$": in the same way it follows that $\mathrm{Corr}(S^{(1)}_{GG} g_1, S^{(2)}_{GG} g_2) = \rho_g\, \tau(S^{(1)}_{GG}, S^{(2)}_{GG})$ (display set inline). The source leaves implicit the isotropy of the covariances of $g_1$ and $g_2$ that this step uses. The same section, after the display of the statement above: hence $\frac{\rho_g}{\rho_b} = \frac{\tau(S^{(1)}_{GG}, S^{(2)}_{GG})}{\tau(S^{(1)}_{GA}, S^{(2)}_{GA})}$ (display set inline). This display does not hold in general; see the description for a counterexample.

## Sources

- K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188, <https://doi.org/10.1002/gepi.22173>, PMCID PMC6375794. Materials and Methods, "Genotype-phenotype model" and "Estimating $\rho_g/\rho_b$".
