# Epistatic modifications of the dihybrid ratio

When one gene masks or interferes with the expression of another (epistasis), the $9:3:3:1$ ratio of a dihybrid cross changes. The source gives three examples: a $9:3:4$ ratio for coat color in mice, a $12:3:1$ ratio for fruit color in summer squash, and a $15:1$ ratio for seed shape in shepherd's purse.

**Setting.** Crosses between double heterozygotes at two unlinked genes. A ratio that totals 16 parts is typical of a two-gene interaction.

**Statement.**

1. Mice: the wild-type coat color agouti ($AA$) is dominant to solid fur ($aa$), and a separate gene $C$ is necessary for pigment. A mouse with $cc$ is albino whatever the $A$ locus has, so $AAcc$, $Aacc$ and $aacc$ are all albino. A cross $AaCc\times AaCc$ gives 9 agouti : 3 solid color : 4 albino, and $C$ is epistatic to $A$.
2. Summer squash: $ww$ with $YY$ or $Yy$ gives yellow fruit and $wwyy$ gives green fruit, but if a dominant $W$ is present the fruit is white regardless of the $Y$ alleles. A cross $WwYy\times WwYy$ gives 12 white : 3 yellow : 1 green.
3. Shepherd's purse: seed shape is controlled by two genes in a dominant epistatic relationship. $aabb$ gives ovoid seeds, and every other genotype gives triangular seeds. A cross $AaBb\times AaBb$ gives 15 triangular : 1 ovoid.
4. The source assumes the interacting genes are not linked.

## Context

Mendel's dihybrid cross with two non-interacting genes gives $9:3:3:1$, and interacting gene pairs are expected to give ratios expressed as 16 parts. The source calls the masked alleles hypostatic and the masking alleles epistatic.

The [Mendelian offspring law at one locus](mendel-law.md) in this folder is the probability law of an offspring's allele count at one biallelic locus given the parents' counts.

## Depends on


- [Mouse coat-color phenotype map](mouse-coat-color-phenotype-map.md)
- [Summer squash fruit-color phenotype map](summer-squash-fruit-color-phenotype-map.md)
- [Shepherd's purse seed-shape phenotype map](shepherds-purse-seed-shape-phenotype-map.md)

## Proof depends on


- [Dihybrid F2 ratio 9:3:3:1 from independent assortment](dihybrid-f2-ratio-from-independent-assortment.md)

## Expansion

Order the four offspring classes by the presence of dominant alleles: both loci, first locus only, second locus only, neither. The phenotype maps specify which classes to combine: first only and neither for albino in mice, both and first only for white in squash, and all but neither for triangular seeds in shepherd's purse. With class weights $9,3,3,1$, these mergers contribute $3+1=4$, $9+3=12$, and $9+3+3=15$ parts, respectively. The remaining prerequisite is the shared derivation of those four weights under independent assortment (OpenStax, §12.3, “Independent Assortment,” Figure 12.16).

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, Section 12.3, "Laws of Inheritance", <https://openstax.org/books/biology-2e/pages/12-3-laws-of-inheritance>, Section "Epistasis", including Figure 12.20.
