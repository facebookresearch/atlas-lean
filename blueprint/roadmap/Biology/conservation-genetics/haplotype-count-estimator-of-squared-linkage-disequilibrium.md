# Haplotype-count estimator of the squared linkage disequilibrium

Take two biallelic loci with alleles $A/a$ and $B/b$, and a phased sample of $n$ haplotypes with counts $(n_{AB},n_{Ab},n_{aB},n_{ab})$, where $n=n_{AB}+n_{Ab}+n_{aB}+n_{ab}$. For population haplotype frequencies $f_{AB},f_{Ab},f_{aB},f_{ab}\ge0$ summing to one, the [linkage disequilibrium](../population-genetics/linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md) is $D=f_{AB}f_{ab}-f_{Ab}f_{aB}$. The haplotype-count estimator of its square $D^2$ is the real number

$$\widehat{D^2}=\frac{n_{AB}(n_{AB}-1)\,n_{ab}(n_{ab}-1)+n_{Ab}(n_{Ab}-1)\,n_{aB}(n_{aB}-1)-2\,n_{AB}\,n_{Ab}\,n_{aB}\,n_{ab}}{n(n-1)(n-2)(n-3)},$$

defined for all counts. It is meant for $n\ge4$.

For $n<4$ the numerator and the denominator are both $0$, and the definition takes the value $0$ by the convention $x/0=0$. That value is a convention, not an estimate of $D^2$: the unbiasedness below concerns $n\ge4$.

## Related results

- [Multinomial form, subset and ordering counts, ordered-draw probabilities and sign of the haplotype-count estimator of `D²`](estimating-squared-linkage-disequilibrium/linkage-diseq-sq-estimator-spec.md) gives the source's multinomial form with coefficients $6$, $6$ and $24$. For $n\ge4$, combining three ordered-configuration probabilities with coefficients $1,1,-2$ gives the statistic when the draws are made without replacement from the recorded sample, and $D^2$ when the draws are independent from the population. It also shows that the estimator is negative at some counts for every $n\ge4$, so it is not the square of an estimate of $D$.
- [Unbiasedness of the haplotype-count estimator of the squared linkage disequilibrium](unbiasedness-of-the-haplotype-count-estimator-of-squared-linkage-disequilibrium.md) shows that its expectation is $D^2$ for multinomial haplotype counts with $n\ge4$.
- [Unbiased estimation of squared linkage disequilibrium from unphased genotypes](unbiased-squared-linkage-disequilibrium-from-unphased-genotypes.md) treats samples in which only two-locus genotypes, not haplotypes, are observed.

## Sources

- [Unbiased Estimation of Linkage Disequilibrium from Unphased Data](<https://doi.org/10.1093/molbev/msz265>), Materials and Methods, subsection 'Estimating Statistics from Phased Data' (unnumbered display for the D^2-hat estimator); A. P. Ragsdale and S. Gravel, Mol. Biol. Evol. 37 (2020) 923-932. The paper gives the multinomial form; the display above expands it in the four haplotype counts. Ragsdale and Gravel credit the ordered-configuration interpretation to Strobeck and Morgan (1978) and Hudson (1985).
