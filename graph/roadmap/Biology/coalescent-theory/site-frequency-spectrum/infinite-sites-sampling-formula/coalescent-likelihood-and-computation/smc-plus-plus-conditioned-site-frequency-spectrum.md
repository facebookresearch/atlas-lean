# SMC++: a distinguished pair with the conditioned site-frequency spectrum

Terhorst, Kamm and Song (2017, Online Methods) keep the hidden state of the pairwise sequentially Markov coalescent, the time to the most recent common ancestor of the two haplotypes of one distinguished individual, and enlarge its emissions: the full emission at a retained site is the pair $(a, b) \in \{0, 1, 2\} \times \{0, 1, \dots, n - 2\}$ of derived-allele counts in the distinguished individual and in the other $n - 2$ undistinguished haplotypes. The law of $(a, b)$ given that the distinguished coalescence time lies in a given interval is the conditioned site-frequency spectrum. Once the conditioning on the coalescence interval is integrated out, the probability that a site has $k$ derived copies among all $n$ haplotypes is the sum of the joint law of $(a, b)$ over $a + b = k$, and summing this probability over the sites gives the expected number of such sites, while summing over $a$ with $b$ fixed gives the spectrum of the $n - 2$ undistinguished haplotypes. The conditioned spectrum is derived in their Supplementary Note with the mutation rate assumed known. The hidden Markov model assumes that observations are conditionally independent given the hidden state, which holds for the distinguished individual alone up to the SMC′ approximation and time discretization but can fail when $n > 2$ and the undistinguished haplotypes are included, whose branch lengths stay correlated along the genome; they therefore emit the full conditioned spectrum only at every $k$-th site, with $k = Cn$ and $C = 400$ in practice. Transitions use a continuous-time conditioned Markov chain approximation derived from the two-locus coalescent with recombination, which integrates over any number of recombinations and back-coalescences between neighbouring sites. The model is fitted by an expectation–maximization algorithm exploiting the sparsity of polymorphic sites, the size history is regularized by fitting a twice continuously differentiable cubic spline, and with several distinguished pairs the log-likelihoods are summed as a composite likelihood (Results). Because the emissions are allele counts, the method needs no phased data.

## Depends on

- [Conditioned site frequency spectrum](../../../genomic-inference-of-genealogies-and-demography/genome-wide-genealogy-inference/conditioned-site-frequency-spectrum.md)
- [The SMC++ curvature-penalized spline objective](smc-plus-plus-spline-roughness-penalty.md)

## Expansion


1. The distinguished-pair hidden state and its transition approximation from the two-locus coalescent.
2. The conditioned site-frequency spectrum given the distinguished coalescence time, and its marginalizations: the $n$-sample spectrum by summing over $a + b = k$ after integrating out the conditioning, and the $(n-2)$-sample spectrum by summing over $a$.
3. The possible failure of conditional independence when $n > 2$ and undistinguished haplotypes are included, and the thinning rule $k = Cn$.
4. The sparse expectation–maximization algorithm, the spline regularization of the size history and the composite likelihood over distinguished pairs, as modelling and estimation choices distinct from the likelihood of the ancestral recombination graph.

The linked curvature-penalized spline objective defines the spline-regularization part of item 4, and the linked conditioned site-frequency spectrum covers only segregating sites. For item 2 the law including monomorphic sites, where $(a,b)=(0,0)$ can have positive mass, remains open. The transition approximation, conditioned emission probabilities and both marginalizations, observation rule at retained and intervening sites, sparse posterior-count recursions and their cost, and composite likelihood over distinguished pairs remain to be developed.

## Sources

- J. Terhorst, J. A. Kamm and Y. S. Song, Robust and scalable inference of population history from hundreds of unphased whole genomes, Nat. Genet. 49 (2017; online 2016), 303–309, Results and Online Methods. <https://doi.org/10.1038/ng.3748>
