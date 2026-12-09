# Between- and within-individual decomposition of multi-context expression

Fix a gene. Let $E_{ic}$ be the expression of individual $i\in\{1,\dots,I\}$ in context $c\in\{1,\dots,C\}$, with every individual measured in every context, and assume each context has been centered and scaled over individuals, $\frac1I\sum_i E_{ic}=0$ and $\frac1I\sum_i E_{ic}^2=1$. Put

$$\bar E_{i\cdot}=\frac1C\sum_{c=1}^C E_{ic},\qquad E^{\mathrm{Shared}}_i=\bar E_{i\cdot},\qquad E^{\mathrm{Specific}}_{ic}=E_{ic}-\bar E_{i\cdot}.$$

Then:

1. **Decomposition.** $E_{ic}=E^{\mathrm{Shared}}_i+E^{\mathrm{Specific}}_{ic}$, the grand mean $\frac{1}{IC}\sum_{i,c}E_{ic}$ being $0$.
2. **Orthogonality.** For each individual $\sum_c E^{\mathrm{Specific}}_{ic}=0$, so in $\mathbb R^{I\times C}$ the shared array $(E^{\mathrm{Shared}}_i)_{i,c}$ and the specific array are orthogonal, and

$$\sum_{i,c}E_{ic}^2=C\sum_i\bigl(E^{\mathrm{Shared}}_i\bigr)^2+\sum_{i,c}\bigl(E^{\mathrm{Specific}}_{ic}\bigr)^2 .$$

## Depends on

- [Group mean of observations](../../../../../../../Probability/linear-models-multivariate/cochran-s-theorem/group-mean.md): the individual mean $\bar E_{i\cdot}$, with individuals as groups

## Remarks

**The source's claims beyond the statement above.** The source notes that its decomposition has "the property that as the correlation of intra-individual noise across contexts increases, the power to detect context-specificity also increases" (Methods, "A formal description of CONTENT").

The source compares this decomposition with orthogonal tissue decomposition (OTD), for which "a mixed effects model is fit as follows: an individual’s expression across all tissues is set as the outcome, the shared expression is modeled as a random individual-level intercept and is estimated using the posterior mean, and the specific expression is treated as the residuals from the fit model (after adjusting for covariates). Under infinite sample sizes, the components of OTD are equivalent to CONTENT(Shared) and CONTENT(Specific)." (Methods, "Comparison to other methods").

The source's generative model: "we assume that the expression of an individual in a given gene and context is a combination of a context-shared genetic component that is shared across different contexts and a context-specific genetic component that is specific to a context, that is $E_c=E^{\mathrm{Shared}}_G+E^{\mathrm{Specific}}_{G,c}+\varepsilon_c$ (1), $E^{\mathrm{Shared}}_G=g\beta$ (2), $E^{\mathrm{Specific}}_{G,c}=g\gamma_c$ (3) where $E_c$ denotes the expression of the individual at the gene in context $c$, … $\beta$ and $\gamma_c$ represent the context-shared and context-specific cis-genetic effects respectively, $g$ the individual’s cis-genotypes and $\varepsilon_c\sim N(0,\sigma_c^2)$ represents the environmental effects (and non-cis-genetic effects) on the individual’s gene expression." (Methods, "An overview of the CONTENT model"). Of the decomposition: "Variables that differ between but not within individuals, e.g. sex and genotype, will have an effect on $(E_{ij\cdot}-E_{\cdot j\cdot})$ but not on $(E_{ijc}-E_{ij\cdot})$. On the other hand, variables that change within individuals but are the same between individuals, e.g. the genetic effect on a specific context, will have an effect on $(E_{ijc}-E_{ij\cdot})$ but not on $(E_{ij\cdot}-E_{\cdot j\cdot})$." (Methods, "Decomposing multilevel data").

## Sources

- M. Thompson, M. G. Gordon, A. Lu, A. Tandon, E. Halperin, A. Gusev, C. J. Ye, B. Balliu and N. Zaitlen, "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods ("An overview of the CONTENT model", Equations (1) to (3); "Decomposing multilevel data", Equations (4) and (5); "A formal description of CONTENT"; "Comparison to other methods"), <https://doi.org/10.1038/s41467-022-33212-0> (PMC9519579).
