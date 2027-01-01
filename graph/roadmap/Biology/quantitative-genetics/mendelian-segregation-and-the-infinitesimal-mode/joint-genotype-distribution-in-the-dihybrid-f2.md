# Joint genotype distribution in the dihybrid F2

**Lemma (Joint genotype distribution of a dihybrid self-cross).** An F1 pea plant heterozygous at the seed-color locus ($Yy$) and the seed-shape locus ($Rr$) is self-crossed. Assume equal segregation at each locus and independent assortment within each gamete. Under random fertilization, the two gametes forming an offspring are independent draws from this gamete distribution. Genotypes are unordered at each locus: $Yy$ includes both $(Y,y)$ and $(y,Y)$, and $Rr$ includes both $(R,r)$ and $(r,R)$. For an F2 offspring, the joint probabilities of the color genotype (row) and shape genotype (column) are the entries below divided by $16$:

$$
\begin{array}{c|ccc}
 & RR & Rr & rr \\
\hline
YY & 1 & 2 & 1 \\
Yy & 2 & 4 & 2 \\
yy & 1 & 2 & 1
\end{array}
$$

**Proof.** At either locus, equal segregation and independent gamete draws give four equally likely ordered allele pairs. Each homozygote comes from one pair and the heterozygote comes from two. Thus the color probabilities $p_C$ and shape probabilities $p_S$ both have weights $(1/4,1/2,1/4)$ in the order shown in the table.

Within each gamete, the color and shape alleles are independent by independent assortment. The two gametes are also independent, so all four allele draws are jointly independent. In particular, the pair of color alleles is independent of the pair of shape alleles. Passing from each ordered pair to its unordered genotype preserves that independence. Hence for every row genotype $g_C$ and column genotype $g_S$, the joint probability is $p_C(g_C)p_S(g_S)$, giving all nine entries.

## Depends on

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, [Section 12.3, “Laws of Inheritance”](https://openstax.org/books/biology-2e/pages/12-3-laws-of-inheritance), “Equal Segregation of Alleles” (the two ways to inherit a heterozygous genotype) and “Independent Assortment” (Figure 12.16 and the immediately following discussion of the equally likely F2 Punnett-square cells and the product rule).
