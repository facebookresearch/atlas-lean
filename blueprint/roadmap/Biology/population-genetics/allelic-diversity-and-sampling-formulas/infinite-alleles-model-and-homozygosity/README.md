# Infinite-alleles model and homozygosity

- [Homozygosity](homozygosity.md)
- [Hdp Homozygosity Scale](hdp-homozygosity-scale.md)
- [Hdp Homozygosity Variance](hdp-homozygosity-variance.md)
- [Homozygosity recursion in the infinite-alleles model](homozygosity-step.md)
- [Equilibrium homozygosity in the infinite-alleles model](eq-homozygosity.md)
- [Equilibrium homozygosity is a fixed point of the recursion](homozygosity-step-eq-homozygosity.md)
- [Uniqueness of the equilibrium homozygosity](homozygosity-step-eq-self-iff.md)
- [Convergence of homozygosity to equilibrium](tendsto-iterate-homozygosity-step.md)
- [Kimura–Crow limit](tendsto-eq-homozygosity.md)
- [Limit $\theta/(1+\theta)$ of the equilibrium heterozygosity](tendsto-one-sub-eq-homozygosity.md)

- [Identity in state of two genes under the stepwise mutation model](identity-in-state-under-stepwise-mutation.md)

- [Stationary identity by descent in the circular stepping-stone model](circular-stepping-stone-model-exact-stationary-i.md)

- [Sampling formula for parent-independent finite-alleles mutation](sampling-formula-for-parent-independent-mutation.md)

- [Percolation models of neutral mutation on Galton–Watson trees](percolation-models-of-neutral-mutation-on-galton-watson-trees/README.md)
- [Central limit theorem for the homozygosity of the hierarchical Dirichlet process](central-limit-theorem-for-homozygosity-of-the-hierarchical-dirichlet-process.md)
- [Diversity bounds from the most frequent allele](diversity-bounds-from-the-most-frequent-allele/README.md)
- [Allelic frequency spectrum of splitting trees](allelic-frequency-spectrum-of-splitting-trees/README.md)
- [Shannon entropy bounds from ranked abundances](shannon-entropy-bounds-from-ranked-abundances/README.md)

## The former parent-independent mutation node

[Sampling formula for parent-independent finite-alleles mutation](sampling-formula-for-parent-independent-mutation.md) replaces a planned node of this folder that also proposed the following; no source cited on that page states them. For two sampled genes, the node proposed that the probability of identity in state is $\sum_{i=1}^K\pi_i^2+(1-\sum_{i=1}^K\pi_i^2)/(1+\theta)$, which for the uniform law $\pi_i=1/K$ would be $\frac1K+(1-\frac1K)\frac1{1+\theta}$, would tend to $1$ as $\theta\downarrow0$, and would tend to $1/(1+\theta)$, the value of the [Kimura–Crow limit](tendsto-eq-homozygosity.md), as $\max_i\pi_i\to0$. For a root of fixed type $a$ rather than one drawn from $\pi$, it proposed the probability $S+\frac{1-S}{1+\theta}+\frac{2\theta(\pi_a-S)}{(1+\theta)(2+\theta)}$, where $S=\sum_{i=1}^K\pi_i^2$, which would equal the value for a root drawn from $\pi$ only when $\pi_a=S$. It also removed types with $\pi_i=0$ before applying its statement, and sketched a proof through the coalescent with killing and a Pólya-urn construction.

## Sources

A. Etheridge, *Some Mathematical Models from Population Genetics*, École d'Été de Probabilités de Saint-Flour XXXIX (2009), Lecture Notes in Mathematics 2012, Springer (2011), [doi:10.1007/978-3-642-16632-7](https://doi.org/10.1007/978-3-642-16632-7): cited by the former node as background on duality, and not checked against the text here.
