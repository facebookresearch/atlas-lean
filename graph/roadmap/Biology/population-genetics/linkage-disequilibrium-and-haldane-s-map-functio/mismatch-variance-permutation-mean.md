# Permutation mean of the mismatch variance in the index of association

For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci and a permutation `σ j` of the
isolates for each locus `j`, let `x^σ` be the sample whose isolate `a` carries allele
`x (σ j a) j` at locus `j`: the alleles are permuted among the isolates independently at each
locus. Then:

* the unbiased gene diversity `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` at each locus `j`, and so
  `V_e = ∑_j h_j * (1 - h_j)`, are the same for `x^σ` as for `x`;
* averaged over the `(n!) ^ l` choices of `σ`, the variance `V_D` of the number of loci at which
  the isolates of a pair of `x^σ` differ, over the `M = n.choose 2` unordered pairs of distinct
  isolates with divisor `M`, is exactly `V_e`;
* if `V_e ≠ 0`, the average over the `(n!) ^ l` choices of `σ` of the standardized index of
  association `I_A^S = (V_D / V_e - 1) / (l - 1)` of `x^σ` is `0`.

LIAN's Monte Carlo test of linkage equilibrium compares `V_D` with its values on such permuted
samples (Haubold and Hudson 2000; LIAN 3.7 documentation, §3.1).
