# Standardized index of association

Let $n$ haploid isolates be typed at $l$ loci, and let $p_{ij}$ be the sample frequency of allele $i$ at locus $j$. Let $h_j=\frac{n}{n-1}(1-\sum_i p_{ij}^2)$, with the sum over the alleles observed at locus $j$. For each unordered pair of distinct isolates, let $D$ count the loci at which their alleles differ. Write $V_D=\frac1M\sum(D-\overline D)^2$ for the population variance, with $\overline D=\frac1M\sum D$, where both sums run over the $M=\binom{n}{2}$ pairs. Define $V_e=\sum_{j=1}^l h_j(1-h_j)$. The **standardized index of association** is

$$I_A^S=\frac{1}{l-1}\left(\frac{V_D}{V_e}-1\right).$$

The index is intended for $n\ge2$, $l\ge2$ and $V_e>0$. The formula uses $t/0=0$ in all divisions; in particular, for $l\ge2$ it gives $-1/(l-1)$ when $V_e=0$.

## Remarks

For the population variance used here, see the [covariance decomposition of $V_D$](../mismatch-variance-eq-add-sum-mismatch-co.md) and the [criterion for $V_e>0$](../expected-mismatch-variance-pos-iff.md). Under [independent uniform permutations of the isolates at each locus](../mismatch-variance-permutation-mean.md), the mean of $V_D$ is $V_e$, and the mean of $I_A^S$ is $0$ if $V_e>0$. A positive observed index means a [positive sum of between-locus mismatch covariances](../standardized-index-of-association-eq-cov.md), not necessarily a significant departure from the permutation null.

The source's claims beyond the statement above. LIAN 3.7 compares the observed mismatch variance with the upper tail of its distribution on shuffled data (§3.1). Its $V_D$ uses divisor $M-1$, but its $V_e$ uses the sum above (§4.2.1 and `summaryStatistics.c`). Daniels et al. used LIAN 3.5 with 10,000 resamplings, and compared the Senegal samples with and without repeated barcodes (Methods, “Data Analysis”, and Results, Table 1).

## Sources

- B. Haubold, *lian, v. 3.7: Program for LInkage ANalysis* (2014), §§3.1, 4.2.1 and the listing of `summaryStatistics.c`, [version 3.7 archive](https://guanine.evolbio.mpg.de/lian/lian_3.7.tgz).
- R. Daniels et al., “Genetic surveillance detects both clonal and epidemic transmission of malaria following enhanced intervention in Senegal”, *PLoS ONE* 8 (2013), e60780, Methods (“Data Analysis”) and Results (Table 1), <https://doi.org/10.1371/journal.pone.0060780>.
