# Phase configurations compatible with a diploid genotype

Fix $L\ge 1$ biallelic loci in genomic order, with the two alleles at each locus encoded by $0$ and $1$. A haplotype is the sequence of alleles on one chromosome copy at these loci, represented by a vector in $\{0,1\}^L$. A complete unphased diploid genotype is a list $g=(g_1,\ldots,g_L)$ in which $g_i$ is the multiset of the two alleles observed at locus $i$. A phase configuration compatible with $g$ is an unordered pair, allowing repetition, of haplotypes $x$ and $y$ such that the multiset of $x_i$ and $y_i$ equals $g_i$ for each $1\le i\le L$. Exchanging the two entire haplotypes does not change the phase configuration.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. R. Browning and B. L. Browning, “Haplotype phasing: existing methods and new developments,” Nature Reviews Genetics 12 (2011), 703–714, doi:10.1038/nrg3054, opening discussion and section “Computational phasing in unrelated individuals.”
