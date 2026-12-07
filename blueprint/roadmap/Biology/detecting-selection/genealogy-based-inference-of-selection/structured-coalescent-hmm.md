# Structured Coalescent HMM

Structured-coalescent hidden-Markov inference for the lineage counts of a labelled local
genealogy at a biallelic infinite-sites locus. Boundary partitions start with the sampled
haplotypes, coarsen toward the past, and end with one lineage. `D` labels the derived samples;
the unique mutation lies above their single lineage at `mutationEpoch`.

Epochs have strictly increasing generation times and positive diploid sizes. Class sizes are
`N i * frequency a`, `N i * (1 - frequency a)`, and `N i`; the observation factors reuse
`tavareProb` at duration divided by twice the class size. Empty allelic classes are absorbing.
The merged product starts at the last positive-frequency epoch, as in the source's indexing.

For any supplied finite, epoch-dependent, selection-dependent Markov transition table `A`,
including the discretized Wright–Fisher model with additive selection, the endpoint-conditioned
trajectory sum equals the tabulated forward likelihood. Backward and forward messages give
every posterior frequency marginal. Positive endpoint mass and positive evidence are explicit
conditions for these conditional probabilities. Distinct grid values identify states with
frequencies. Zero is absorbing in backward time, excluding recurrent mutations.

With the transition and observation tables precomputed, `inferenceWork` counts additions,
multiplications, and divisions in both passes, the prior normalizer, and all posteriors. Its bound
`12 * K * d^2` expresses `O(K d^2)`, while fixed endpoints leave `d^(K-1)` trajectories.
The likelihood is for the observed lineage counts, without additional labelled-topology factors.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, "An approximate full-likelihood method for inferring selection and allele frequency trajectories from DNA sequence data", PLoS Genetics 15 (2019), e1008384, Materials and methods, equations (1)–(4), (9)–(10). https://doi.org/10.1371/journal.pgen.1008384
