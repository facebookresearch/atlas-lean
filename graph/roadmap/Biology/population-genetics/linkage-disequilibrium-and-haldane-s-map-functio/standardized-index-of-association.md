# Standardized index of association

**Standardized index of association** (Haubold and Hudson 2000). For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, isolate `a` carrying allele
`x a j` at locus `j`, let `p_ij = #{a | x a j = i} / n` be the sample frequency of allele `i` at
locus `j`, and `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` the unbiased gene diversity at locus `j`,
the sum running over the alleles that occur at `j`. For an unordered pair `{a, b}` of distinct
isolates let `D` be the number of loci `j` with `x a j ≠ x b j`, and let
`V_D = (1 / M) * ∑ (D - D̄) ^ 2`, where `D̄ = (1 / M) * ∑ D`, be the variance of `D` over the
`M = n.choose 2` pairs, the sums running over the pairs. With `V_e = ∑_j h_j * (1 - h_j)`, the
standardized index of association is

`I_A^S = (V_D / V_e - 1) / (l - 1)`.

The index is meant for `n ≥ 2`, `l ≥ 2` and `V_e > 0`; the divisions are read with Lean's
convention `t / 0 = 0`. Here `V_D / V_e - 1` is the index of association `I_A` of Maynard Smith
et al. (1993, Eq. 3), who write `h_j = 1 - ∑_i p_ij ^ 2` without the factor `n / (n - 1)`. The
LIAN 3.7 documentation (§4.2.1) gives the formulas for `h_j` and `I_A^S` used here and divides
`I_A` by `l - 1`, citing Hudson (1994) for its scaling with `l - 1`; LIAN 3.7's code divides by
`M - 1` instead of `M` in `V_D` and leaves `V_e` unchanged.

## Remarks

For the variance with divisor $M$ used here, see the [covariance decomposition of $V_D$](mismatch-variance-eq-add-sum-mismatch-co.md) and the [criterion for $V_e>0$](expected-mismatch-variance-pos-iff.md). Under [independent uniform permutations of the isolates at each locus](mismatch-variance-permutation-mean.md), the mean of $V_D$ is $V_e$, and the mean of $I_A^S$ is $0$ if $V_e>0$. For $l\ge2$, a positive observed index means a [positive sum of between-locus mismatch covariances](standardized-index-of-association-eq-cov.md), not necessarily a significant departure from the permutation null.

The source's claims beyond the statement above. LIAN 3.7 compares the observed mismatch variance with the upper tail of its distribution on shuffled data (§3.1). Its $V_D$ divides by $M-1$, while its $V_e$ is the sum $\sum_j h_j(1-h_j)$ of the $h_j$ given in §4.2.1 (listing of `summaryStatistics.c`, §6.2). Daniels et al. used LIAN 3.5 with 10,000 resamplings, and compared the Senegal samples with and without repeated barcodes (Methods, “Data Analysis”, and Results, Table 1).

## Sources

- B. Haubold and R. R. Hudson, “LIAN 3.0: detecting linkage disequilibrium in multilocus data”, *Bioinformatics* 16 (2000), 847–849, <https://doi.org/10.1093/bioinformatics/16.9.847>, the program and index that both works below cite (LIAN 3.7 documentation, reference [2]; Daniels et al., reference 10).
- B. Haubold, *lian, v. 3.7: Program for LInkage ANalysis* (2014), §§3.1, 4.2.1 and the listing of `summaryStatistics.c` (§6.2), [version 3.7 archive](https://guanine.evolbio.mpg.de/lian/lian_3.7.tgz).
- R. Daniels et al., “Genetic surveillance detects both clonal and epidemic transmission of malaria following enhanced intervention in Senegal”, *PLoS ONE* 8 (2013), e60780, Methods (“Data Analysis”) and Results (Table 1), <https://doi.org/10.1371/journal.pone.0060780>.
