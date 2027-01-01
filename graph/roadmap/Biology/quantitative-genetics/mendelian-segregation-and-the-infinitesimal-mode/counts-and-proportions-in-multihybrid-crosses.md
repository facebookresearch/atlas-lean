# Counts and proportions in a multihybrid cross

For a cross between two parents heterozygous at $n$ independently sorting gene pairs with completely dominant and recessive alleles, under the assumptions below, the number of different F1 gametes is $2^n$, the number of different F2 genotypes is $3^n$, and the number of different F2 phenotypes is $2^n$. For a tetrahybrid cross, $1/256$ of the offspring are homozygous recessive for all four genes and $81/256$ show the dominant phenotype at all four.

**Setting.** $n$ is the number of heterozygous gene pairs, that is, the genes segregating two alleles each. A cross between $AaBb$ and $AaBb$ has $n=2$, and a cross between $AABb$ and $AABb$ has $n=1$ because $A$ is not heterozygous. Assume equal segregation (each parent transmits either allele at a gene with probability $1/2$), mutually independent allele choices across the genes, and independent fertilization: the two parental gametes that unite are drawn independently. At each gene assume complete dominance, with the phenotype at that gene depending only on the genotype there, so that the genes do not interact.

**Statement.**

1. Number of different F1 gametes: $2^n$. Number of different F2 genotypes: $3^n$. Number of different F2 phenotypes: $2^n$.
2. For a trihybrid cross the F2 phenotypic ratio is $27:9:9:9:3:3:3:1$. With 3 yellow : 1 green, 3 round : 1 wrinkled and 3 tall : 1 dwarf, the forked-line method gives the yellow, round and tall class the weight $3\times3\times3=27$ in that ratio.
3. For a tetrahybrid cross between individuals heterozygous at all four genes, the fraction homozygous recessive at each gene is $1/4$, so $(1/4)^4=1/256$ of the offspring are homozygous recessive at all four.
4. The probability of a homozygous dominant at a gene is $1/4$ and of a heterozygote is $1/2$, so of a dominant phenotype is $1/4+1/2=3/4$ by the sum rule, and the probability of the dominant phenotype at all four genes is $(3/4)^4=81/256$ by the product rule.
5. A Punnett square for four genes would need a $16\times16$ grid with 256 boxes.

## Context

The forked-line method multiplies the monohybrid probabilities along each path. The probability method adds the probabilities of disjoint alternatives (the sum rule for "or") and multiplies the probabilities of independent events (the product rule for "and"), gene by gene.

The [Mendelian offspring law at one locus](mendel-law.md) in this folder is the probability law of an offspring's allele count at one biallelic locus given the parents' counts.

## Depends on

## Proof depends on


- [Equally likely gamete patterns under independent assortment](equally-likely-gamete-patterns.md)
- [Mendelian offspring law at one locus](mendel-law.md)
- [The F2 product rule across independently assorting loci](f2-product-rule-across-independent-loci.md)

## Expansion

Item 1 is Table 12.5 of the source. Items 2 to 5 are the source's worked statements in the sections "Forked-Line Method" and "Probability Method".

The gamete-pattern lemma explains which allele patterns can occur and why they are equally likely. The F2 product rule combines the one-locus offspring probabilities to justify the trihybrid and tetrahybrid probability calculations in items 2 to 4. A general counting argument remains to show how the ordered pairs of parental gametes in a Punnett square give rise to the distinct genotype and phenotype counts in Table 12.5.

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, Section 12.3, "Laws of Inheritance", <https://openstax.org/books/biology-2e/pages/12-3-laws-of-inheritance>, Sections "Forked-Line Method", "Probability Method" and "General Rules for Multihybrid Crosses" (Table 12.5).
