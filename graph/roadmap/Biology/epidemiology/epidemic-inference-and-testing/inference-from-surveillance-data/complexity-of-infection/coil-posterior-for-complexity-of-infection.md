# COIL posterior for complexity of infection

This page sets out how COIL turns a SNP barcode from one blood sample into a probability distribution over the sample's complexity of infection (COI). COI is the number of distinct haploid parasite lineages the sample contains.

**Model.** A sample contains $C \in \{1, 2, \dots\}$ haploid parasite lineages drawn independently from the population. A barcode consists of biallelic assays $i = 1, \dots, A$ with alternate-allele frequency $p_i \in (0, 1)$, in linkage equilibrium with one another. For assay $i$, $X_i$ is the number of lineages carrying the alternate allele. The true outcome $G_i$ of the assay is one of three: reference only ($X_i = 0$), alternate only ($X_i = C$), or polymorphic ($0 < X_i < C$). $G_i^*$ is the observed outcome of assay $i$, and $G^* = (G_i^*)_i$ is the observed barcode over the assays that did not fail. Let $E$ be a $3 \times 3$ row-stochastic matrix with $E_{gh} = \mathbb P(\text{observed } h \mid \text{true } g)$. $\pi(C)$ is a prior on $\{1, \dots, C_{\max}\}$, where $C_{\max}$ is the largest COI considered.

**Theorem.** Under this model,
$$X_i \mid C \sim \operatorname{Binomial}(C, p_i),$$
hence
$$\mathbb P(\text{ref} \mid C) = (1 - p_i)^C, \quad \mathbb P(\text{alt} \mid C) = p_i^C, \quad \mathbb P(\text{poly} \mid C) = 1 - (1 - p_i)^C - p_i^C .$$
The probability of an observed outcome $h$ is $\mathbb P(G_i^* = h \mid C) = \sum_g \mathbb P(G_i = g \mid C)\,E_{gh}$. With a prior $\pi(C)$ on $\{1, \dots, C_{\max}\}$ (uniform up to the barcode's detection limit by default), assay independence gives
$$\mathbb P(C \mid G^*) = \frac{\pi(C)\prod_{i} \mathbb P(G_i^* \mid C)}{\sum_{C'} \pi(C')\prod_{i} \mathbb P(G_i^* \mid C')},$$
where failed assays are omitted from the product. The maximum a posteriori value and a credible set summarize the sample's COI.

## Expansion

Each lineage independently carries the alternate allele with probability $p_i$, which gives the binomial law and the three outcome probabilities. The error model is a hidden-state channel: summing over the true outcome gives the observed-outcome probabilities. Independence across assays turns the barcode likelihood into a product, and Bayes' rule over the finite set of COI values gives the posterior.

## Sources

- K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4, <https://doi.org/10.1186/1475-2875-14-4>, PMCID PMC4417311. Methods (binomial model of alternate-allele counts, three assay outcomes, error matrix, posterior with uniform prior up to COI five).
