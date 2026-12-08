# IBD haplotype score

Let individuals $i$ and $j$ share a finite set $S$ of identity-by-descent (IBD) segments over the 22 autosomes, inferred from phased genotypes, with IBD2 regions masked. For a segment $s$ let $l_s \ge 0$ be its genetic length, with $\sum_{s \in S} l_s > 0$ and $i_s \in \{0,1\}$ the index of the haplotype of $i$ on which it lies, and let $S_c \subseteq S$ be the segments on chromosome $c$.

**Definition.** The haplotype score of $i$ in the pair $(i,j)$ is

$$h_i(ij) = \frac{\sum_{c} \max\Bigl\{\sum_{s \in S_c} l_s\, \mathbf 1(i_s = 0),\ \sum_{s \in S_c} l_s\, \mathbf 1(i_s = 1)\Bigr\}}{\sum_{s \in S} l_s} \in \Bigl[\tfrac12, 1\Bigr],$$

the length-weighted, per-chromosome fraction of shared IBD that lies on a single haplotype of $i$. The per-chromosome maximum is needed because haplotype labels are not coordinated across chromosomes.

**Single and mixed haplotypes.** For either individual of the pair, if on every chromosome the shared segments of positive length lie on one of its haplotypes, its score is $1$; if on some chromosome both of its haplotypes carry positive shared length, its score is below $1$.

## Remarks

The source's claims beyond the statement above. Section "Haplotype score classifier", on half-siblings: "all the IBD segments that they share should be on the same haplotype"; on the younger individual of a grandparent–grandchild or avuncular pair: "should share all IBD on the same haplotype"; on the older individual: "should share the IBD across both parental haplotypes". Section "Orienting pairs in a pedigree using haplotype scores": "most incorrect assignments occur when the difference in haplotype scores is close to zero".

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), <https://doi.org/10.1093/genetics/iyaf094> (PMC12341879; Equations (1) and (2), section "Haplotype score classifier", and section "Orienting pairs in a pedigree using haplotype scores").
