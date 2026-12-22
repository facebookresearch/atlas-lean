# Unbiased estimation of squared linkage disequilibrium from unphased genotypes

Let $f_{AB},f_{Ab},f_{aB},f_{ab}$ be the four haplotype frequencies at two biallelic loci. Each diploid individual receives two independent haplotypes with this law (random union of gametes). Sample $n\geq4$ individuals independently. For each individual observe only the counts $i,j\in\{0,1,2\}$ of alleles $A,B$, not which alleles belong to the same haplotype. Write $g_{ij}$ for the resulting nine genotype probabilities and $N_{ij}$ for their sample counts, with the [multinomial law](../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real.md). The parameter is the square of the [gametic linkage disequilibrium](../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md), $D=f_{AB}f_{ab}-f_{Ab}f_{aB}$.

Define $u_A(i)=i/2$, $u_a(i)=1-i/2$, $v_B(j)=j/2$, and $v_b(j)=1-j/2$. For $h\in\{A,a\}$ and $t\in\{B,b\}$ put

$$x_{ht}=\sum_{i,j}u_h(i)v_t(j)g_{ij}.$$

These are weights obtained by splitting the double heterozygote equally between the two phases, not estimates of individual phase. Under random union of gametes, $D=2(x_{AB}x_{ab}-x_{Ab}x_{aB})$. Expand its square as a polynomial in the **nine genotype probabilities**:

$$4(x_{AB}x_{ab}-x_{Ab}x_{aB})^2=\sum_{\alpha}c_{\alpha}\prod_{i,j}g_{ij}^{\alpha_{ij}},\qquad \sum_{i,j}\alpha_{ij}=4.$$

For integers $m,r\geq0$, write $(m)_r=m(m-1)\cdots(m-r+1)$, with $(m)_0=1$ and $(m)_r=0$ for $r>m$. Then

$$\widehat{D^2}=\sum_{\alpha}c_{\alpha}\frac{\prod_{i,j}(N_{ij})_{\alpha_{ij}}}{(n)_4},\qquad \mathbb E[\widehat{D^2}]=D^2.$$

To see why, fix four ordered genotype categories with multiplicities $\alpha$. Given the counts, the fraction in the sum is the probability of seeing that ordered configuration when drawing four distinct sampled individuals without replacement. Before conditioning on the counts, those individuals have independent genotypes of law $g$, so the probability is $\prod_{i,j}g_{ij}^{\alpha_{ij}}$. Linearity gives the result. Substituting sample proportions into the polynomial instead would not make this correction for repeated use of the same individual. The [phased estimator](haplotype-count-estimator-of-squared-linkage-disequilibrium.md) uses four **haplotype** categories rather than nine diploid genotype categories. Neither result asserts an unbiased estimate of the normalized ratio $r^2$.

## Depends on

- [Linkage disequilibrium of a two-locus gamete law](../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md)
- [Multinomial mass function](../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real.md)

## Proof depends on

## Sources

- A. P. Ragsdale and S. Gravel, [Unbiased Estimation of Linkage Disequilibrium from Unphased Data](<https://doi.org/10.1093/molbev/msz265>), *Molecular Biology and Evolution* 37 (2020), 923–932. In [the published text](<https://pmc.ncbi.nlm.nih.gov/articles/PMC7038669/>), Table 2 specifies the random-mating genotype table. Materials and Methods, “Estimating Statistics from Unphased Data,” gives the four split-phase weights, the composite covariance identity (4), the displayed polynomial for $D^2$, and the unbiased monomial substitution (5). “Tradeoffs and Limitations” explains why random mating matters.
