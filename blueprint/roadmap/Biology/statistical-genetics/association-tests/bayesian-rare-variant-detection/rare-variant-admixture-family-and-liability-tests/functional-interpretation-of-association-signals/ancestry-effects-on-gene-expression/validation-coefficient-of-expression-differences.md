# Validation coefficient of expression differences

This page asks how much of the gene expression difference observed between two source populations is heritable. It answers by comparing that difference with how expression depends on genome-wide ancestry in samples admixed from those populations.

Let $e_{gs}$ be the normalized expression of gene $g$ in sample $s$, and $\theta_s \in [0,1]$ the genome-wide proportion of ancestry from population 1 ($\theta_s = 1$ for samples of population 1, $0$ for population 2, fractional for admixed samples). Let $\nu_{gs}$ be the residual contribution to $e_{gs}$ that ancestry does not predict. For each gene $g$, let $\tilde a_{g,\mathrm{pop}}$ be the slope of the regression of $e_{gs}$ on $\theta_s$ over the unadmixed samples of the two populations. Let $\tilde a_{g,\mathrm{adm}}$ be the slope of the same regression over the admixed samples. The sampling-error correction scales the $\tilde a_{g,\mathrm{pop}}$ so that their sampling error adds nothing to $\sum_g \tilde a_{g,\mathrm{pop}}^2$.

**Definition.** The validation model is

$$e_{gs} = a_g \theta_s + \nu_{gs} \ \ (\text{unadmixed samples}), \qquad e_{gs} = c\, a_g \theta_s + \nu_{gs} \ \ (\text{admixed samples}),$$

where $a_g$ is the mean expression difference between the two populations and $c$ is a single coefficient shared by all genes. Fitting by alternating least squares in $a_g$ and $c$, or alternatively by regressing per-gene admixed slopes $\tilde a_{g,\mathrm{adm}}$ on per-gene population differences $\tilde a_{g,\mathrm{pop}}$ with a sampling-error correction to $\sum_g \tilde a_{g,\mathrm{pop}}^2$, estimates the fraction $c$ of observed population differences that is heritable.

## Expansion

The two fitting procedures are distinct; the source reports that on its data they produced identical estimates of $c$, which it takes as a sign that both find the best fit to the model. If observed differences between the source populations were entirely genetic and additive, admixed individuals would show a linear dependence on ancestry with the same slope, giving $c = 1$; environmental or batch differences between source populations do not transmit to admixed individuals and pull $c$ below $1$. Noise in the admixed data does not bias the slope regression, but noise in $\tilde a_{g,\mathrm{pop}}$ inflates the denominator, which the correction removes. The source obtains $c = 0.43$ for 4,197 genes (versus $0.96$ for genotypes).

## Sources

- A. L. Price, N. Patterson, D. C. Hancks, S. Myers, D. Reich, V. G. Cheung and R. S. Spielman, "Effects of cis and trans genetic ancestry on gene expression in African Americans", *PLoS Genetics* 4 (2008), e1000294, Materials and Methods, section "Validation Coefficient c of CEU versus YRI Gene Expression Differences in AA Samples", <https://doi.org/10.1371/journal.pgen.1000294> (PMC2586034).
