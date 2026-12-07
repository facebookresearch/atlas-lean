# Between- and within-individual decomposition of multi-context expression

Fix a gene. Let $E_{ic}$ be the expression of individual $i\in\{1,\dots,I\}$ in context $c\in\{1,\dots,C\}$, with every individual measured in every context, and assume each context has been centered and scaled over individuals, $\frac1I\sum_i E_{ic}=0$ and $\frac1I\sum_i E_{ic}^2=1$. Put

$$\bar E_{i\cdot}=\frac1C\sum_{c=1}^C E_{ic},\qquad E^{\mathrm{Shared}}_i=\bar E_{i\cdot},\qquad E^{\mathrm{Specific}}_{ic}=E_{ic}-\bar E_{i\cdot}.$$

Then:

1. **Decomposition.** $E_{ic}=E^{\mathrm{Shared}}_i+E^{\mathrm{Specific}}_{ic}$, the grand mean $\frac{1}{IC}\sum_{i,c}E_{ic}$ being $0$.
2. **Orthogonality.** For each individual $\sum_c E^{\mathrm{Specific}}_{ic}=0$, so in $\mathbb R^{I\times C}$ the shared array $(E^{\mathrm{Shared}}_i)_{i,c}$ and the specific array are orthogonal, and

$$\sum_{i,c}E_{ic}^2=C\sum_i\bigl(E^{\mathrm{Shared}}_i\bigr)^2+\sum_{i,c}\bigl(E^{\mathrm{Specific}}_{ic}\bigr)^2 .$$

3. **Genetic content.** Under the generative model $E_{ic}=g_i^\top\beta+g_i^\top\gamma_c+\varepsilon_{ic}$, with cis-genotypes $g_i$, context-shared effects $\beta$, context-specific effects $\gamma_c$ and noise $\varepsilon_{i\cdot}$ independent of $g_i$,

$$E^{\mathrm{Shared}}_i=g_i^\top(\beta+\bar\gamma)+\bar\varepsilon_{i\cdot},\qquad E^{\mathrm{Specific}}_{ic}=g_i^\top(\gamma_c-\bar\gamma)+(\varepsilon_{ic}-\bar\varepsilon_{i\cdot}),$$

with $\bar\gamma=\frac1C\sum_c\gamma_c$. Only the deviation $\gamma_c-\bar\gamma$ is identified as context specific.
4. **Removal of correlated noise.** If the intra-individual noise is exchangeable, $\operatorname{Var}\varepsilon_{ic}=\sigma^2$ and $\operatorname{Corr}(\varepsilon_{ic},\varepsilon_{ic'})=\rho$ for $c\ne c'$, then

$$\operatorname{Var}\bigl(\varepsilon_{ic}-\bar\varepsilon_{i\cdot}\bigr)=\sigma^2(1-\rho)\Bigl(1-\frac1C\Bigr),$$

so the noise in the specific component does not increase as the cross-context noise correlation $\rho$ rises.

## Depends on

- [Group mean of observations](../../../../../../../Probability/linear-models-multivariate/cochran-s-theorem/group-mean.md): the individual mean $\bar E_{i\cdot}$, with individuals as groups

## Expansion

The source notes that its decomposition has "the property that as the correlation of intra-individual noise across contexts increases, the power to detect context-specificity also increases" (Methods, "A formal description of CONTENT").

The source compares this decomposition with orthogonal tissue decomposition (OTD), for which "a mixed effects model is fit as follows: an individual’s expression across all tissues is set as the outcome, the shared expression is modeled as a random individual-level intercept and is estimated using the posterior mean, and the specific expression is treated as the residuals from the fit model (after adjusting for covariates). Under infinite sample sizes, the components of OTD are equivalent to CONTENT(Shared) and CONTENT(Specific)." (Methods, "Comparison to other methods").

## Sources

- M. Thompson, M. G. Gordon, A. Lu, A. Tandon, E. Halperin, A. Gusev, C. J. Ye, B. Balliu and N. Zaitlen, "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods ("Decomposing multilevel data", Equations (1) to (5); "A formal description of CONTENT"; "Comparison to other methods"), <https://doi.org/10.1038/s41467-022-33212-0> (PMC9519579).
