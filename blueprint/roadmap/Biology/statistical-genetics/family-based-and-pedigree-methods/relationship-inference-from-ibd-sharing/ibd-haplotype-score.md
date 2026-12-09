# Haplotype scores of second-degree relative pairs

For a pair $(i, j)$ of relatives, consider the identity-by-descent (IBD) segments they share, with IBD2 regions masked, and the parental haplotype of each individual on which each segment lies; the haplotype score $h_i(ij)$ (see Related topics) describes the IBD sharing on different haplotypes.

- A half-sibling pair is related through only a single parent, so all the IBD segments that the two share should be on the same haplotype of each.
- In a grandparent–grandchild or avuncular pair, the genetically younger individual (the grandchild, or the niece or nephew) should share all IBD on the same haplotype, and the genetically older individual (the grandparent, or the aunt or uncle) should share the IBD across both parental haplotypes.

## Remarks

**The source's version.**

> Because half-sibling pairs are related through only a single parent, all the IBD segments that they share should be on the same haplotype, i.e. the paternal haplotype for paternal half-siblings. However, in a grandparent–grandchild/avuncular (GPAV) pair, the genetically younger individual (the grandchild or the niece/nephew) should share all IBD on the same haplotype, but the genetically older individual (grandparent or aunt/uncle) should share the IBD across both parental haplotypes.

— C. M. Williams et al. (2025), section "Haplotype score classifier".

> In the Himba, haplotype scores correctly orient $>98$% of grandparent–grandchild and avuncular pairs, and 99.5% of parent–offspring pairs. Note that most incorrect assignments occur when the difference in haplotype scores is close to zero, suggesting there may be a cutoff where the difference in *h* is too small to accurately orient a pair.

— C. M. Williams et al. (2025), section "Orienting pairs in a pedigree using haplotype scores".

## Related topics

- [Haplotype Score](haplotype-score.md)
- [IBD haplotype score and its single-haplotype criterion](haplotype-score-spec.md)

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), <https://doi.org/10.1093/genetics/iyaf094> (PMC12341879; sections "Haplotype score classifier" and "Orienting pairs in a pedigree using haplotype scores").
