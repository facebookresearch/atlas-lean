# Context-shared and context-specific components of expression

When gene expression is measured in several contexts (tissues or cell types) of the same individuals, each individual's profile splits into a between-individual mean, shared across contexts, and within-individual deviations, specific to each context. Genetic predictors are fitted to each component separately and recombined by regression into a full per-context predictor for transcriptome-wide association.

- [Shared](shared.md)
- [Specific](specific.md)
- [Mean Effect](mean-effect.md)
- [Genetic Expression](genetic-expression.md)
- [Between- and within-individual decomposition of multi-context expression](between-within-decomposition.md)
- [Full multi-context expression predictor from shared and specific genetic components](full-multi-context-expression-predictor-from-shared-and-specific-components.md)

## Remarks

**The source's claims beyond the statement above.** The source notes that, with its decomposition, the power for detecting context-specificity rises as intra-individual noise is more strongly correlated across contexts (Methods, "A formal description of CONTENT").

The source compares this decomposition with orthogonal tissue decomposition (OTD), which fits a mixed effects model with an individual's expression over all tissues as outcome, models the shared expression as a random intercept at the individual level, estimated by its posterior mean, and takes the specific expression to be the residuals of the fitted model (after adjustment for covariates); in the limit of infinite samples, OTD's components coincide with CONTENT(Shared) and CONTENT(Specific) (Methods, "Comparison to other methods").

The source's generative model: an individual's expression of a gene in a context is made up of a context-shared genetic component, common to all contexts, and a context-specific genetic component, proper to that context, $E_c=E^{\mathrm{Shared}}_G+E^{\mathrm{Specific}}_{G,c}+\varepsilon_c$ (1), $E^{\mathrm{Shared}}_G=g\beta$ (2), $E^{\mathrm{Specific}}_{G,c}=g\gamma_c$ (3), with $E_c$ the individual's expression of the gene in context $c$, $\beta$ and $\gamma_c$ the context-shared and the context-specific cis-genetic effects, $g$ the individual's cis-genotypes, and $\varepsilon_c\sim N(0,\sigma_c^2)$ the effects of environment, together with non-cis-genetic effects, on the individual's expression of the gene (Methods, "An overview of the CONTENT model"). Of the decomposition: variables that vary between individuals but not within them, such as sex and genotype, affect $(E_{ij\cdot}-E_{\cdot j\cdot})$ and not $(E_{ijc}-E_{ij\cdot})$, whereas variables varying inside one individual but equal across individuals, such as the genetic effect in one specific context, affect $(E_{ijc}-E_{ij\cdot})$ and not $(E_{ij\cdot}-E_{\cdot j\cdot})$ (Methods, "Decomposing multilevel data").

## Sources

- M. Thompson, M. G. Gordon, A. Lu, A. Tandon, E. Halperin, A. Gusev, C. J. Ye, B. Balliu and N. Zaitlen, "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods ("An overview of the CONTENT model", Equations (1) to (3); "Decomposing multilevel data", Equations (4) and (5); "A formal description of CONTENT"; "Comparison to other methods"), <https://doi.org/10.1038/s41467-022-33212-0> (PMC9519579).
