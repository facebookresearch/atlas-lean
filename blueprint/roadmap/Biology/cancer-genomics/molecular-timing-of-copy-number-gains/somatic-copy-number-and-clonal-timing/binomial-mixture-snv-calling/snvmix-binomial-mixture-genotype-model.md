# Binomial mixture genotype model with MAP-EM parameter fitting

At a genomic position $i$ with $N_i$ aligned reads, let $a_i$ be the number of reads matching the reference allele, and let the genotype $G_i \in \{aa, ab, bb\}$ (homozygous reference, heterozygous, homozygous non-reference) have prior $\Pr(G_i = k) = \pi_k$. SNVMix1 assumes

$$p(a_i \mid G_i = k, N_i, \mu) = \mathrm{Binom}(a_i \mid \mu_k, N_i),$$

with $\mu_k$ the probability that a read from genotype $k$ shows the reference allele (expected near $1$, $0.5$ and $0$). The genotype posterior is

$$\gamma_i(k) = \frac{\pi_k \mathrm{Binom}(a_i \mid \mu_k, N_i)}{\sum_{j} \pi_j \mathrm{Binom}(a_i \mid \mu_j, N_i)} .$$

With conjugate priors $\pi \sim \mathrm{Dirichlet}(\delta)$ and $\mu_k \sim \mathrm{Beta}(\alpha_k, \beta_k)$, the parameters are fitted over $T$ training positions by EM, which alternates genotype assignment with the updates

$$\pi_k^{\mathrm{new}} = \frac{\sum_{i=1}^{T} I(G_i = k) + \delta_k}{\sum_j \bigl(\sum_{i=1}^{T} I(G_i = j) + \delta_j\bigr)}, \qquad \mu_k^{\mathrm{new}} = \frac{\sum_{i} I(G_i = k)\, a_i + \alpha_k - 1}{\sum_{i} I(G_i = k)\, N_i + \alpha_k + \beta_k - 2},$$

until the complete-data log-posterior stops increasing. The $\mu_k$ update is the mode of the Beta posterior of $\mu_k$, and the $\pi_k$ update, counts plus pseudocounts over their total, is the mean of the Dirichlet posterior of $\pi$. The source calls this fit MAP EM: "We use the expectation maximization (EM) algorithm to find a *maximum a posteriori* (MAP) estimate of the parameters given some training data" (Section 1.3), and "Our approach to inference involves learning the parameters θ by fitting the model to training data using MAP EM" (Section 2.1). Fitting starts from the prior means $\pi_k = \delta_k/\sum_j \delta_j$ and $\mu_k = \alpha_k/(\alpha_k+\beta_k)$, with each position first assigned a genotype of largest posterior; ties are broken in the order $aa$, $ab$, $bb$. It assumes $a_i \le N_i$, $\delta_k > 0$, $\alpha_k, \beta_k \ge 1$ and a positive denominator in every $\mu_k$ update made, takes the Beta factors at the endpoints by continuity, and sets $\log 0 = -\infty$. A position is called a variant when $\gamma_i(ab) + \gamma_i(bb)$ is large.

## Remarks

**The source's claims beyond the statement above.**

> In Figure 2, we show how the posterior probability of each of these three states increases with more depth, which demonstrates the theoretical qualities of our approach.

— R. Goya et al. (2010), Section 1.3.

> Theoretical behavior of SNVmix at depths of 2, 3, 5, 10, 15, 20, 35, 50 and 100. The plots show how the distribution of marginal probabilities changes with the number of reference alleles given the model parameters fit to a 10× breast cancer genome dataset.

— R. Goya et al. (2010), legend of Fig. 2, panel (A).

## Sources

- Goya R, Sun MG, Morin RD, Leung G, Ha G, Wiegand KC, et al. SNVMix: predicting single nucleotide variants from next-generation sequencing of tumors. *Bioinformatics* (2010), Introduction, "Related work" (Section 1.3) and the legend of Fig. 2; Methods, "SNVMix model specification", "Prior distributions", "Model fitting and parameter estimation" and "Modeling base and mapping qualities", equations (1)–(8). DOI <https://doi.org/10.1093/bioinformatics/btq040>. PMCID PMC2832826.
