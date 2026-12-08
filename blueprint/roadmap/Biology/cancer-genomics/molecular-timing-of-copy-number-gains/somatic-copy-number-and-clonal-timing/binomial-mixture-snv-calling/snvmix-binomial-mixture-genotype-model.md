# Binomial mixture genotype model with EM parameter fitting

At a genomic position $i$ with $N_i$ aligned reads, let $a_i$ be the number of reads matching the reference allele, and let the genotype $G_i \in \{aa, ab, bb\}$ (homozygous reference, heterozygous, homozygous non-reference) have prior $\Pr(G_i = k) = \pi_k$. SNVMix1 assumes

$$p(a_i \mid G_i = k, N_i, \mu) = \mathrm{Binom}(a_i \mid \mu_k, N_i),$$

with $\mu_k$ the probability that a read from genotype $k$ shows the reference allele (expected near $1$, $0.5$ and $0$). The genotype posterior is

$$\gamma_i(k) = \frac{\pi_k \mathrm{Binom}(a_i \mid \mu_k, N_i)}{\sum_{j} \pi_j \mathrm{Binom}(a_i \mid \mu_j, N_i)} .$$

With conjugate priors $\pi \sim \mathrm{Dirichlet}(\delta)$ and $\mu_k \sim \mathrm{Beta}(\alpha_k, \beta_k)$, the parameters are fitted over $T$ training positions by EM, which alternates genotype assignment with the updates below, the first of which is the source's equation (3) as in the publisher PDF (Goya et al., *Bioinformatics* 26(6):730 (2010), §2.3),

$$\pi_k^{\mathrm{new}} = \frac{\sum_{i=1}^{T} I(G_i = k) + \delta_k}{\sum_j \bigl(\sum_{i=1}^{T} I(G_i = j) + \delta_j\bigr)}, \qquad \mu_k^{\mathrm{new}} = \frac{\sum_{i=1}^{T} I(G_i = k)\, a_i + \alpha_k - 1}{\sum_{i=1}^{T} I(G_i = k)\, N_i + \alpha_k + \beta_k - 2},$$

until the complete-data log-posterior stops increasing. A position is called a variant when $\gamma_i(ab) + \gamma_i(bb)$ is large.

## Remarks

The page assumes the indicator-weighted form of equation (4). The source prints the indicator as an exponent, $\sum_i a_i^{I(G_i=k)}$ over $\sum_i N_i^{I(G_i=k)}$ (publisher PDF, §2.3; an image in the HTML copies).

**The source's version.**

> We use the expectation maximization (EM) algorithm to find a *maximum a posteriori* (MAP) estimate of the parameters given some training data

— R. Goya et al. (2010), Section 1.3.

> Our approach to inference involves learning the parameters θ by fitting the model to training data using MAP EM

— R. Goya et al. (2010), Section 2.1.

> In Figure 2, we show how the posterior probability of each of these three states increases with more depth, which demonstrates the theoretical qualities of our approach.

— R. Goya et al. (2010), Section 1.3.

> Theoretical behavior of SNVmix at depths of 2, 3, 5, 10, 15, 20, 35, 50 and 100. The plots show how the distribution of marginal probabilities changes with the number of reference alleles given the model parameters fit to a 10× breast cancer genome dataset.

— R. Goya et al. (2010), legend of Fig. 2, panel (A).

## Related topics

- [Dirichlet mean eq paper Mix](../../dirichlet-mean-eq-paper-mix.md)
- [Mode mu eq](../../mode-mu-eq.md)
- [Printed Mu Terms eq](../../printed-mu-terms-eq.md)

## Sources

- Goya R, Sun MG, Morin RD, Leung G, Ha G, Wiegand KC, et al. SNVMix: predicting single nucleotide variants from next-generation sequencing of tumors. *Bioinformatics* (2010), Introduction, "Related work" (Section 1.3) and the legend of Fig. 2; Methods, "SNVMix model specification", "Prior distributions", "Model fitting and parameter estimation" and "Modeling base and mapping qualities", equations (1)–(8). DOI <https://doi.org/10.1093/bioinformatics/btq040>. PMCID PMC2832826.
