# Between- and within-individual decomposition of multi-context expression

Fix a gene. Let $E_{ic}$ be the expression of individual $i\in\{1,\dots,I\}$ in context $c\in\{1,\dots,C\}$ ($I, C \ge 1$), with every individual measured in every context, and assume each context has been centered and scaled over individuals, $\frac1I\sum_i E_{ic}=0$ and $\frac1I\sum_i E_{ic}^2=1$. Put

$$\bar E_{i\cdot}=\frac1C\sum_{c=1}^C E_{ic},\qquad E^{\mathrm{Shared}}_i=\bar E_{i\cdot},\qquad E^{\mathrm{Specific}}_{ic}=E_{ic}-\bar E_{i\cdot},$$

the [shared](shared.md) and [specific](specific.md) expression.

Then:

1. **Decomposition.** $E_{ic}=E^{\mathrm{Shared}}_i+E^{\mathrm{Specific}}_{ic}$, the grand mean $\frac{1}{IC}\sum_{i,c}E_{ic}$ being $0$.
2. **Orthogonality.** For each individual $\sum_c E^{\mathrm{Specific}}_{ic}=0$, so in $\mathbb R^{I\times C}$ the shared array $(E^{\mathrm{Shared}}_i)_{i,c}$ and the specific array are orthogonal, and

$$\sum_{i,c}E_{ic}^2=C\sum_i\bigl(E^{\mathrm{Shared}}_i\bigr)^2+\sum_{i,c}\bigl(E^{\mathrm{Specific}}_{ic}\bigr)^2 .$$

3. **Generative model.** Let $g_i$ (genotype vectors in $\mathbb R^K$) and $\varepsilon_{ic}$ (noise) be random variables on a probability space, each individual's noise vector $(\varepsilon_{ic})_c$ independent of $g_i$, let $\beta, \gamma_1, \dots, \gamma_C \in \mathbb R^K$, and let the [model expression](genetic-expression.md) be $g_i \cdot \beta + g_i \cdot \gamma_c + \varepsilon_{ic}$, with [mean effect](mean-effect.md) $\bar\gamma = \frac1C\sum_c \gamma_c$. For every realization, its shared expression is $g_i \cdot (\beta + \bar\gamma) + \bar\varepsilon_{i\cdot}$ and its specific expression is $g_i \cdot (\gamma_c - \bar\gamma) + (\varepsilon_{ic} - \bar\varepsilon_{i\cdot})$, where $\bar\varepsilon_{i\cdot} = \frac1C \sum_c \varepsilon_{ic}$. For every $\delta \in \mathbb R^K$, replacing $\beta$ by $\beta + \delta$ and every $\gamma_c$ by $\gamma_c - \delta$ leaves the model expression and the deviations $\gamma_c - \bar\gamma$ unchanged. If moreover, for every individual, the noise vector is exchangeable (its law does not change when the contexts are permuted), each $\varepsilon_{ic}$ is square integrable with variance $\sigma^2 > 0$, and the correlation of $\varepsilon_{ic}$ and $\varepsilon_{ic'}$ is $\rho$ for all $c \ne c'$, then their covariance is $\sigma^2 \rho$ and

    $$\operatorname{Var}\bigl(\varepsilon_{ic} - \bar\varepsilon_{i\cdot}\bigr) = \sigma^2 (1 - \rho)\Bigl(1 - \frac1C\Bigr),$$

    a nonincreasing function of $\rho$.

## Remarks

**The source's claims beyond the statement above.** The source notes that, with its decomposition, the power for detecting context-specificity rises as intra-individual noise is more strongly correlated across contexts (Methods, "A formal description of CONTENT").

The source compares this decomposition with orthogonal tissue decomposition (OTD), which fits a mixed effects model with an individual's expression over all tissues as outcome, models the shared expression as a random intercept at the individual level, estimated by its posterior mean, and takes the specific expression to be the residuals of the fitted model (after adjustment for covariates); in the limit of infinite samples, OTD's components coincide with CONTENT(Shared) and CONTENT(Specific) (Methods, "Comparison to other methods").

The source's generative model: an individual's expression of a gene in a context is made up of a context-shared genetic component, common to all contexts, and a context-specific genetic component, proper to that context, $E_c=E^{\mathrm{Shared}}_G+E^{\mathrm{Specific}}_{G,c}+\varepsilon_c$ (1), $E^{\mathrm{Shared}}_G=g\beta$ (2), $E^{\mathrm{Specific}}_{G,c}=g\gamma_c$ (3), with $E_c$ the individual's expression of the gene in context $c$, $\beta$ and $\gamma_c$ the context-shared and the context-specific cis-genetic effects, $g$ the individual's cis-genotypes, and $\varepsilon_c\sim N(0,\sigma_c^2)$ the effects of environment, together with non-cis-genetic effects, on the individual's expression of the gene (Methods, "An overview of the CONTENT model"). Of the decomposition: variables that vary between individuals but not within them, such as sex and genotype, affect $(E_{ij\cdot}-E_{\cdot j\cdot})$ and not $(E_{ijc}-E_{ij\cdot})$, whereas variables varying inside one individual but equal across individuals, such as the genetic effect in one specific context, affect $(E_{ijc}-E_{ij\cdot})$ and not $(E_{ij\cdot}-E_{\cdot j\cdot})$ (Methods, "Decomposing multilevel data").

## Sources

- M. Thompson, M. G. Gordon, A. Lu, A. Tandon, E. Halperin, A. Gusev, C. J. Ye, B. Balliu and N. Zaitlen, "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods ("An overview of the CONTENT model", Equations (1) to (3); "Decomposing multilevel data", Equations (4) and (5); "A formal description of CONTENT"; "Comparison to other methods"), <https://doi.org/10.1038/s41467-022-33212-0> (PMC9519579). The source does not print the zero individual residual sums, the sum-of-squares split, the model identities, the shift statement or the specific-noise variance.
