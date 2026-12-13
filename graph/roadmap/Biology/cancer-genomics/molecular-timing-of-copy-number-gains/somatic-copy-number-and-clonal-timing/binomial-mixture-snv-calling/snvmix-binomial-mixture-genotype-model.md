# Binomial mixture genotype model with EM parameter fitting

At a genomic position $i$ with $N_i$ aligned reads, let $a_i$ be the number of reads matching the reference allele, and let the genotype $G_i \in \{aa, ab, bb\}$ (homozygous reference, heterozygous, homozygous non-reference) have prior $\Pr(G_i = k) = \pi_k$. SNVMix1 assumes

$$p(a_i \mid G_i = k, N_i, \mu) = \mathrm{Binom}(a_i \mid \mu_k, N_i),$$

with $\mu_k \in [0, 1]$ the probability that a read from genotype $k$ shows the reference allele (expected near $1$, $0.5$ and $0$). The genotype posterior is

$$\gamma_i(k) = \frac{\pi_k \mathrm{Binom}(a_i \mid \mu_k, N_i)}{\sum_{j} \pi_j \mathrm{Binom}(a_i \mid \mu_j, N_i)} .$$

With conjugate priors $\pi \sim \mathrm{Dirichlet}(\delta)$ and $\mu_k \sim \mathrm{Beta}(\alpha_k, \beta_k)$, where $\alpha_k, \beta_k \ge 1$, the parameters are fitted over $T$ training positions by hard-assignment iteration. The fit starts at the prior means, $\pi_k = \delta_k / \sum_j \delta_j$ and $\mu_k = \alpha_k / (\alpha_k + \beta_k)$, and alternates genotype assignment, which picks a posterior maximizer for each position with ties going to the earlier class, with the updates below, the first of which is the source's equation (3) as in the publisher PDF (Goya et al., *Bioinformatics* 26(6):730 (2010), §2.3),

$$\pi_k^{\mathrm{new}} = \frac{\sum_{i=1}^{T} I(G_i = k) + \delta_k}{\sum_j \bigl(\sum_{i=1}^{T} I(G_i = j) + \delta_j\bigr)}, \qquad \mu_k^{\mathrm{new}} = \frac{\sum_{i=1}^{T} I(G_i = k)\, a_i + \alpha_k - 1}{\sum_{i=1}^{T} I(G_i = k)\, N_i + \alpha_k + \beta_k - 2}.$$

Assume that every attempted $\mu$ update has a positive denominator. At every step of the fit, every position has positive evidence $\sum_j \pi_j \mathrm{Binom}(a_i \mid \mu_j, N_i) > 0$. Iteration stops at the first step where the complete-data score does not strictly increase; no finite termination is claimed. For an explicit threshold $c$, position $i$ is called a variant iff $c \le \gamma_i(ab) + \gamma_i(bb)$.

## Related topics

- [Dirichlet mean eq paper Mix](../../dirichlet-mean-eq-paper-mix.md)
- [Mode mu eq](../../mode-mu-eq.md)
- [Printed Mu Terms eq](../../printed-mu-terms-eq.md)

## Sources

- Goya R, Sun MG, Morin RD, Leung G, Ha G, Wiegand KC, et al. SNVMix: predicting single nucleotide variants from next-generation sequencing of tumors. *Bioinformatics* (2010), Introduction, "Related work" (Section 1.3) and the legend of Fig. 2; Methods, "SNVMix model specification", "Prior distributions", "Model fitting and parameter estimation" and "Modeling base and mapping qualities", equations (1)–(8). DOI <https://doi.org/10.1093/bioinformatics/btq040>. PMCID PMC2832826.
