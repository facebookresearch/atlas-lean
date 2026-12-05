# Mismatch frequency and variance at a locus in the index of association

For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci and a locus `j`, let `D_j` be
`1` on an unordered pair of distinct isolates that carry different alleles at `j` and `0`
otherwise, and let `D` be the number of loci at which the pair differs. Over the
`M = n.choose 2` pairs, with divisor `M`:

* `D = ∑_k D_k` on every pair;
* the mean of `D_j`, the fraction of the pairs that differ at `j`, is the unbiased gene
  diversity `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)`, where `p_ij = #{a | x a j = i} / n` and the
  sum runs over the alleles that occur at `j`;
* the variance of `D_j` is `h_j * (1 - h_j)`;
* the mean of `D` is `∑_k h_k`;
* `0 ≤ h_j ≤ 1`.

For `n ≥ 2` the mean of `D_j` is the probability that a pair drawn uniformly at random differs
at `j`. For `n ≤ 1` there is no pair, and the means, the variance and `h_j` are `0`. Maynard
Smith et al. (1993, Eqs. 1–2) give the mean of `D` and its variance expected with no linkage
disequilibrium in the same form, with `1 - ∑_i p_ij ^ 2` (no factor `n / (n - 1)`) in place of
`h_j`. LIAN compares the variance of `D` with `V_e = ∑_j h_j * (1 - h_j)` computed from the
unbiased `h_j` above (Haubold and Hudson 2000; LIAN 3.7 documentation, §1 and §4.2.1, and the
listing of `summaryStatistics.c`), which by this theorem is the sum over the loci of the
variances of the `D_j`.
