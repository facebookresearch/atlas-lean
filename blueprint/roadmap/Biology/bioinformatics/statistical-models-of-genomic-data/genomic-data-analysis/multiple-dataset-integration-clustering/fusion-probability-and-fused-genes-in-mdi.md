# Fusion probability and fused genes in MDI

This page defines how Multiple Dataset Integration (MDI) uses its posterior samples to decide whether a gene tends to be allocated to the same cluster in every dataset of a chosen subcollection of datasets.

**Setting.** Genes $i = 1, \dots, n$ are observed in $K$ datasets, $x_{ik}$ being the measurement of gene $i$ in dataset $k$, and $x = (x_{ik})$ denotes all the observed data. Each dataset is a finite Dirichlet-multinomial allocation (DMA) mixture with the same number $N$ of components, and $c_{ik} \in \{1, \dots, N\}$ is the component allocation of gene $i$ in dataset $k$. Multiple Dataset Integration (MDI) couples the allocations of each gene across datasets through a dependent allocation prior with association parameters $\phi_{kl} \ge 0$ for the dataset pairs. Component $c$ in dataset $k$ is identified with component $c$ in dataset $l$, so equal allocations mean the same cluster. Posterior Gibbs samples are draws of the allocations (together with the other model parameters) from the posterior given $x$, produced by a Gibbs sampler.

**Definition.** For a subset $S \subseteq \{1, \dots, K\}$ the posterior fusion probability of gene $i$ across $S$ is $\Pr(c_{ik} \text{ equal for all } k \in S \mid x)$, estimated by the fraction of posterior Gibbs samples in which the allocations agree; gene $i$ is called *fused* across $S$ when this probability exceeds $1/2$.

## Expansion

Inference is by Gibbs sampling over allocations, mixture weights, component parameters and the $\phi_{kl}$; fused genes are then grouped into a single clustering by maximizing the posterior expected adjusted Rand index among sampled partitions.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani, D. L. Wild, "Bayesian correlated clustering to integrate multiple datasets", Bioinformatics 28 (2012) 3290–3297, Section 2.4 (Extracting fused clusters from posterior samples), <https://doi.org/10.1093/bioinformatics/bts595> (PMC3519452).
