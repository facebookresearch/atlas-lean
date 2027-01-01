# The F2 product rule across independently assorting loci

**Lemma (Clark, Douglas and Choi, §12.3, “Forked-Line Method” and “Probability Method”).** Let $n$ be a positive integer. Suppose both F1 parents are heterozygous at the same $n$ biallelic loci, indexed by $i\in\{1,\ldots,n\}$. In each parent's gamete, assume equal segregation (each allele at a locus is transmitted with probability $1/2$) and mutual independence of allele choices across loci. Assume random fertilization in the sense that the two parental gametes that unite are drawn independently. At each locus, assume complete dominance and that the phenotype depends only on the genotype at that locus. Specify either a genotype at every locus or a phenotype at every locus. For each $i$, let $p_i$ be the probability of its specified outcome in the cross restricted to locus $i$. The probability that an F2 offspring has all the specified outcomes is

$$
\prod_{i=1}^{n} p_i.
$$

By [Equally likely gamete patterns under independent assortment](equally-likely-gamete-patterns.md), each parent's allele choices have a uniform product distribution. Independent fertilization makes the ordered pair of gamete patterns uniform, as illustrated by the equally likely Punnett-square cells in Figure 12.16. Reading an ordered pair of patterns locus by locus therefore gives independent pairs of transmitted alleles. The genotype, and hence the phenotype, at each locus is determined by its own pair, so the probabilities along a forked-line path multiply. The [Mendelian offspring law at one locus](mendel-law.md) supplies the genotype probabilities before genotypes with the same phenotype are grouped. The [Dihybrid F2 ratio 9:3:3:1 from independent assortment](dihybrid-f2-ratio-from-independent-assortment.md) illustrates the phenotype calculation for two loci.

## Depends on

- [Mendelian offspring law at one locus](mendel-law.md)

## Proof depends on

- [Equally likely gamete patterns under independent assortment](equally-likely-gamete-patterns.md)

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, §12.3, <https://openstax.org/books/biology-2e/pages/12-3-laws-of-inheritance>, “Equal Segregation of Alleles,” “Independent Assortment” (Figure 12.16 and the equally likely Punnett-square cells), “Forked-Line Method” (Figure 12.17 and the path-multiplication rule), “Probability Method” (genotype and phenotype proportions), and “Epistasis” (final paragraph contrasting interacting and noninteracting genes).
