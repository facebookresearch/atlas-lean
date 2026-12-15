# Single mutation frequency spectrum convolution decomposition and CHES inversion

In large whole-genome and whole-exome samples, rare derived alleles frequently include copies that are identical by state rather than identical by descent, owing to recurrent mutation at the same site. As a result, the observed site frequency spectrum (SFS) depends strongly on the local mutation rate and conflates mutational recurrence with drift, demography, and selection.

To decouple recurrent mutation from the population-genetic processes governing a single allelic lineage, Ghosh, Williams, Schraiber, and Simons (2026) introduce the **single mutation frequency spectrum (SMFS)**, defined as the frequency spectrum of alleles descended from a single mutational event. For rare alleles, the SFS with recurrent mutation is expressed as a weighted sum of self-convolutions of the SMFS. The authors show that both forward-in-time and backward-in-time models with recurrent mutation can be recast in terms of the SMFS, and develop **combinatorial hierarchic estimation of the SMFS (CHES)** to infer the SMFS directly from rare-allele frequency data across mutation-rate classes.

## Depends on

- [Independent-Poisson model of latent mutations under variable population size](../poisson-mutation-on-the-kingman-genealogy/latent-recurrent-mutations-of-rare-variants/independent-poisson-model-of-latent-mutations-under-variable-population-size.md)
- [Rare-allele site frequency spectrum of the Feller branching diffusion with recurrent mutation](rare-allele-sfs-of-feller-branching-diffusion.md)

## Expansion

This roadmap node is marked `not_ready` pending transcription of the exact formal definitions, hypotheses, equations, and section locators from the published accepted manuscript of Ghosh, Williams, Schraiber, and Simons (2026). A full expansion should break this node into ready pages covering:

1. Exact definition of the single mutation frequency spectrum (SMFS) and the weighted self-convolution representation expressing the rare-allele SFS with recurrent mutation in terms of the SMFS, with exact domain and rare-allele assumptions from the paper.
2. Equivalence theorems recasting the forward-in-time branching/diffusion model and backward-in-time coalescent model with recurrent mutation in terms of the SMFS.
3. Exact statement and algebraic invertibility / consistency properties of the combinatorial hierarchic estimation of the SMFS (CHES) recursion recovering the SMFS from observed rare-allele SFS counts.

## Sources

- D. Ghosh, K. Williams, J. Schraiber, and Y. Simons, "Accounting for recurrent mutation in the frequency spectrum of rare alleles", *Genetics* (2026), iyag333 (published online 19 November 2026), <https://doi.org/10.1093/genetics/iyag333> (PMID 43051232; preprint bioRxiv, 31 May 2026, <https://doi.org/10.64898/2026.05.29.728884>), Abstract.
