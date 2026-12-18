# Phase invariance of the SMC++ likelihood

Take $m\ge 1$ diploid individuals with complete genotypes at the same $L\ge 1$ ordered biallelic loci, and fix one distinguished individual. At each locus, encode the ancestral allele by $0$ and the derived allele by $1$. For each $1\le i\le L$, let $a_i\in\{0,1,2\}$ count the derived alleles of the distinguished individual and let $b_i\in\{0,\ldots,2m-2\}$ count the derived alleles of the other individuals at locus $i$. Fix a thinning schedule $T\subseteq\{1,\ldots,L\}$ of loci with full observations, such as the multiples of a fixed integer $k\ge 1$. At locus $i$, the observation is $(a_i,b_i)$ if $i\in T$ and $a_i$ alone if $i\notin T$. Neither count changes when the two alleles of any individual are exchanged at any locus. Thus the observation sequence in genomic order is identical for every choice of one compatible phase configuration per individual. At every model parameter value, the SMC++ likelihood, defined as the model probability of that sequence, is the same for all those choices.

## Depends on

- [Phase configurations compatible with a diploid genotype](diploid-phase-configurations.md)
- [SMC++: a distinguished pair with the conditioned site-frequency spectrum](smc-plus-plus-conditioned-site-frequency-spectrum.md)

## Proof depends on

None.

## Sources

- J. Terhorst, J. A. Kamm and Y. S. Song, “Robust and scalable inference of population history from hundreds of unphased whole genomes,” Nature Genetics 49 (2017), 303–309, doi:10.1038/ng.3748, Online Methods, “Theoretical model for SMC++” and “Thinning.”
