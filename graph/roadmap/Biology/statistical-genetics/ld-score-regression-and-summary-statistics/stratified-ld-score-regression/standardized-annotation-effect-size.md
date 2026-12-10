# Standardized annotation effect size $\tau^*$ in stratified LD-score regression

Let $S$ be a set of $M_{h^2} = |S|$ SNPs, $a_c(j)$ real-valued annotations and $\tau_c$ coefficients, so that the linear per-SNP heritability of an annotation vector $x$ is $\sum_c \tau_c x_c$ and the model-implied heritability is $h_g^2 = \sum_{j \in S} \sum_c a_c(j)\tau_c$. Let $\mathrm{sd}_c$ be the population standard deviation of $a_c$ over $S$ (the square root of the mean over $S$ of the squared deviation from the mean of $a_c$ over $S$). The **per-standardized-annotation effect size** of annotation $c$ is the change in linear per-SNP heritability when $a_c$ increases from $0$ to $\mathrm{sd}_c$ with the other annotations at $0$, divided by the mean model-implied per-SNP heritability $h_g^2/M_{h^2}$:

$$\tau_c^* = \frac{M_{h^2}\, \mathrm{sd}_c}{h_g^2}\, \tau_c,$$

with $\tau_c^* = 0$ when $h_g^2 = 0$.

## Remarks

The source's claims beyond the statement above. Gazal et al. (2017), Online Methods: $\tau_c^*$ is "defined as the additive change in per-SNP heritability associated to a 1 standard deviation increase in the value of the annotation, divided by the average per-SNP heritability over all SNPs for the trait", where "$\mathrm{sd}_c$ is the standard deviation of the annotation $a_c$"; Results: "we note that $\tau^*$ can be compared across annotations and across traits".

## Sources

- S. Gazal, H. K. Finucane, N. A. Furlotte et al., "Linkage disequilibrium-dependent architecture of human complex traits shows action of negative selection", *Nature Genetics* 49 (2017), 1421–1427, <https://doi.org/10.1038/ng.3954> (PMC6133304). Equations (1) and (6)–(8) and the quintile-heritability formula in the Online Methods, as numbered in the preprint version that was read.
