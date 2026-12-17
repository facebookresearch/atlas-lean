# Haplotype scores of second-degree relative pairs

For a pair $(i, j)$ of relatives, consider the identity-by-descent (IBD) segments they share, with IBD2 regions masked, and the parental haplotype of each individual on which each segment lies; the haplotype score $h_i(ij)$ (see Related topics) describes the IBD sharing on different haplotypes.

- A half-sibling pair is related through only a single parent, so all the IBD segments that the two share should be on the same haplotype of each.
- In a grandparent–grandchild or avuncular pair, the genetically younger individual (the grandchild, or the niece or nephew) should share all IBD on the same haplotype, and the genetically older individual (the grandparent, or the aunt or uncle) should share the IBD across both parental haplotypes.

## Remarks

**The source's version.**

C. M. Williams et al. (2025), section "Haplotype score classifier": a half-sibling pair is related through one parent only, so all the IBD segments it shares should lie on one haplotype, the paternal one in the case of paternal half-siblings; in a grandparent–grandchild/avuncular (GPAV) pair, by contrast, the member who is genetically younger (the grandchild, or the niece or nephew) is expected to have all of its IBD on a single haplotype, whereas the member who is genetically older (the grandparent, or the aunt or uncle) should share it over both of its parental haplotypes.

C. M. Williams et al. (2025), section "Orienting pairs in a pedigree using haplotype scores": in the Himba sample, orienting pairs by their haplotype scores gives the right direction for $>98$% of avuncular and grandparent–grandchild pairs and for parent–offspring pairs in 99.5% of cases, and most wrong assignments arise when the two haplotype scores are nearly equal, which suggests that a gap in *h* below some cutoff may be too small for a pair to be oriented accurately.

## Related topics

- [Haplotype Score](haplotype-score.md)
- [IBD haplotype score and its single-haplotype criterion](haplotype-score-spec.md)

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), <https://doi.org/10.1093/genetics/iyaf094> (PMC12341879; sections "Haplotype score classifier" and "Orienting pairs in a pedigree using haplotype scores").
