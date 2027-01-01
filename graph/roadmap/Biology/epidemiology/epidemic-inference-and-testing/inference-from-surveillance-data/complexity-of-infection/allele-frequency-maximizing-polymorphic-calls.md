# Allele frequency maximizing polymorphic calls

A biallelic assay on a mixed sample of haploid parasite lineages reports a polymorphic call when both alleles are present. This page asks which allele frequency makes such a call most likely when the number of lineages is fixed. That question bears on which assays best help COIL separate COI levels.

**Setting.** A sample contains $C \in \{1, 2, \dots\}$ haploid parasite lineages drawn independently from the population. A biallelic assay $i$ has alternate-allele frequency $p_i \in (0, 1)$, and the number $X_i$ of lineages carrying the alternate allele satisfies $X_i \mid C \sim \operatorname{Binomial}(C, p_i)$. The assay is error-free, so it reports polymorphic exactly when $0 < X_i < C$, with

$$\mathbb P(\text{poly} \mid C) = 1 - (1 - p_i)^C - p_i^C .$$

**Lemma.** For a single error-free assay, $\mathbb P(\text{poly} \mid C)$, viewed as a function of $p_i \in (0, 1)$ and for fixed $C \ge 2$, is maximized at $p_i = 1/2$.

## Remarks

The source's claims beyond the statement above. Assays with high minor-allele frequency, and more assays, both separate the distributions of the number of polymorphic calls across COI levels (Results, Figure 1 and its discussion).

## Sources

- K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4, <https://doi.org/10.1186/1475-2875-14-4>, PMCID PMC4417311. Methods (binomial model of alternate-allele counts and the three assay outcomes); Results (Figure 1 and its discussion: higher MAF increases separation of the polymorphic-call distributions). The maximization statement is derived here.
