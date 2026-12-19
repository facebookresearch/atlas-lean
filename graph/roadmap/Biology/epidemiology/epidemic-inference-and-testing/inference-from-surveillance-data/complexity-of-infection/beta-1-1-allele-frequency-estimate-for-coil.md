# Beta(1,1) allele-frequency estimate for COIL

COIL needs the allele frequencies of a barcode's assays. When these are not known for a population, COIL estimates them from the samples themselves. This page records that estimate, computed from the samples that appear to carry a single parasite lineage.

**Setting.** A barcode consists of biallelic assays $i = 1, \dots, A$, and $p_i \in (0, 1)$ is the alternate-allele frequency of assay $i$ in the parasite population. A presumed single infection is a sample with no polymorphic calls. Among the $n_i$ presumed single infections with a call at assay $i$, $k_i$ carry the alternate allele.

**Lemma.** If $p_i$ is unknown it is estimated from presumed single infections (samples with no polymorphic calls) under a $\operatorname{Beta}(1, 1)$ prior, giving $\hat p_i = (k_i + 1)/(n_i + 2)$ for $k_i$ alternate calls among $n_i$ single infections.

## Sources

- K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4, <https://doi.org/10.1186/1475-2875-14-4>, PMCID PMC4417311. Methods (minor allele frequencies estimated from singleton infections with a Beta(1,1) prior).
