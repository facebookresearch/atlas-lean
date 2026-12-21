# Quality-weighted read likelihood for genotype calling

Extend the binomial mixture genotype model by treating, for each read $j$ at position $i$, the reference indicator $a_{ij}$ and the correct-alignment indicator $z_{ij}$ as latent, and observing instead the base-call quality $q_{ij} \in [0,1]$ (probability that the base call is correct) and the mapping quality $r_{ij} \in [0,1]$ (probability that the alignment is correct). Marginalizing $a_{ij}$ and $z_{ij}$, and assuming that a misaligned read carries no information (reference or not with probability $\tfrac12$), the likelihood of genotype $k$ is

$$p(q_{1:N_i}, r_{1:N_i} \mid G_i = k, \mu_k) \propto \prod_{j=1}^{N_i} \Bigl[ 0.5 (1 - r_{ij}) + r_{ij}\bigl((1 - q_{ij})(1 - \mu_k) + q_{ij} \mu_k\bigr) \Bigr],$$

for reads whose base call matches the reference; for a read showing the non-reference base, $\mu_k$ and $1 - \mu_k$ exchange roles in the bracket. The genotype posterior is $\pi_k$ times this likelihood, normalized over $k$, and the M-step of the EM fit is unchanged.

## Depends on

- [Binomial mixture genotype model with EM parameter fitting](snvmix-binomial-mixture-genotype-model.md)

## Remarks

**The source's version.**

R. Goya et al. (2010), Section 2.4: the model builds in the uncertainty of the base and of the mapping, so these quantities need not be thresholded.

R. Goya et al. (2010), Section 2.4: Figure 2 shows how the model behaves in theory on simulated data with base qualities that vary; it does equally well on datasets whose base calls have a mean certainty of ∼80% or more, which suggests that cutting base calls off at Q20 on the Phred scale (99% certainty; Morin *et al.*, 2008) or at Q30 (99.9% certainty; Ley *et al.*, 2008) may be too strict.

## Sources

- Goya R, Sun MG, Morin RD, Leung G, Ha G, Wiegand KC, et al. SNVMix: predicting single nucleotide variants from next-generation sequencing of tumors. *Bioinformatics* (2010), Methods, "SNVMix model specification", "Prior distributions", "Model fitting and parameter estimation" and "Modeling base and mapping qualities", equations (1)–(8). DOI <https://doi.org/10.1093/bioinformatics/btq040>. PMCID PMC2832826.
