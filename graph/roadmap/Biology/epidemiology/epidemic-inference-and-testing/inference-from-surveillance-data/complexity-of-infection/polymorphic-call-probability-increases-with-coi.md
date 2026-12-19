# Polymorphic-call probability increases with COI

A biallelic assay on a sample of several haploid parasite lineages reports a polymorphic call when both alleles are present. This page asks how the chance of such a call depends on the number of lineages in the sample. That dependence is what lets COIL tell COI levels apart.

**Setting.** A sample contains $C \in \{1, 2, \dots\}$ haploid parasite lineages drawn independently from the population. A biallelic assay $i$ has alternate-allele frequency $p_i \in (0, 1)$, and the number $X_i$ of lineages carrying the alternate allele satisfies $X_i \mid C \sim \operatorname{Binomial}(C, p_i)$. The assay is error-free, so it reports polymorphic exactly when $0 < X_i < C$, with
$$\mathbb P(\text{poly} \mid C) = 1 - (1 - p_i)^C - p_i^C .$$

**Lemma.** For a single error-free assay, $\mathbb P(\text{poly} \mid C)$ increases strictly with $C$.

## Expansion

For monotonicity, $\mathbb P(\text{poly} \mid C+1) - \mathbb P(\text{poly} \mid C) = p_i(1 - p_i)^C + (1 - p_i)p_i^C > 0$.

## Sources

- K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4, <https://doi.org/10.1186/1475-2875-14-4>, PMCID PMC4417311. Results (Figure 1 and its discussion: separation of polymorphic-call distributions across COI levels). The monotonicity statement is derived here.
