# Haplotype-count estimator of the squared linkage disequilibrium

Take two biallelic loci with alleles $A/a$ and $B/b$, haplotype frequencies $f=(f_{AB},f_{Ab},f_{aB},f_{ab})$ on the probability simplex and linkage disequilibrium $D=f_{AB}f_{ab}-f_{Ab}f_{aB}$. From $n\ge4$ phased haplotypes with counts $(n_{AB},n_{Ab},n_{aB},n_{ab})$, $n_{AB}+n_{Ab}+n_{aB}+n_{ab}=n$, the haplotype-count estimator of $D^2$ is

$$\widehat{D^2}=\frac{n_{AB}(n_{AB}-1)\,n_{ab}(n_{ab}-1)+n_{Ab}(n_{Ab}-1)\,n_{aB}(n_{aB}-1)-2\,n_{AB}\,n_{Ab}\,n_{aB}\,n_{ab}}{n(n-1)(n-2)(n-3)} .$$

In the form in which Ragsdale and Gravel write it, each term is the number of four-element subsets of the sample with a given haplotype composition, divided by $\binom n4$ and by the number of orderings of that composition:

$$\widehat{D^2}=\frac{\binom{n_{AB}}{2}\binom{n_{ab}}{2}}{\binom{4}{2,0,0,2}\binom n4}+\frac{\binom{n_{Ab}}{2}\binom{n_{aB}}{2}}{\binom{4}{0,2,2,0}\binom n4}-\frac{2\,n_{AB}n_{Ab}n_{aB}n_{ab}}{\binom{4}{1,1,1,1}\binom n4},$$

with multinomial coefficients $6$, $6$ and $24$. The three terms estimate the probabilities that four ordered draws show the haplotypes $(AB,AB,ab,ab)$, $(Ab,Ab,aB,aB)$ and $(AB,Ab,aB,ab)$, which are $f_{AB}^2f_{ab}^2$, $f_{Ab}^2f_{aB}^2$ and $f_{AB}f_{Ab}f_{aB}f_{ab}$. The estimator is not the square of an estimate of $D$, and it can be negative.

## Remarks

It needs phased haplotypes; the estimator from unphased two-locus genotype counts is a different and much longer polynomial. This ordered-sampling interpretation predates Ragsdale and Gravel, who credit Strobeck and Morgan and Hudson; their paper also treats a different estimation problem for unphased genotypes.

## Depends on

- [Linkage disequilibrium of a two-locus gamete law](../population-genetics/linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md)

## Sources

- [Unbiased Estimation of Linkage Disequilibrium from Unphased Data](<https://doi.org/10.1093/molbev/msz265>), Materials and Methods, subsection 'Estimating Statistics from Phased Data' (unnumbered displays for the D-hat and D^2-hat estimators); A. P. Ragsdale and S. Gravel, Mol. Biol. Evol. 37 (2020) 923-932. Definition of the phased-data D^2 estimator as a sum of multinomial-normalized subset counts and the interpretation of each term as the probability of an ordered four-haplotype configuration.
