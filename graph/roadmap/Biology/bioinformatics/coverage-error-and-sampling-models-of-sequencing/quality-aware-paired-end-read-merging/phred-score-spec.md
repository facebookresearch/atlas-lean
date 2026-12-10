# Relations between the Phred quality score and the base-call error probability

**Relations between the Phred quality score and the base-call error probability** (Zhang et
al. 2014, Section 2.1; Cock et al. 2010, Equation 1, section "Sanger FASTQ format" and Table 1).
Let `Q(e) = -10 log₁₀ e` be the Phred quality score of a base call with error probability `e`
(`phredScore`), and `e(Q) = 10 ^ (-Q / 10)` the error probability that a score `Q` encodes
(`ReadMixtureContamination.phredErrorProb`). Then:

1. for every score `Q ∈ ℤ≥0`, `0 < e(Q) ≤ 1`, and for every `e ∈ (0, 1]`, `Q(e) = Q` if and only
   if `e = e(Q)`;
2. `e(10) = 10⁻¹`, `e(20) = 10⁻²`, `e(30) = 10⁻³` and `e(40) = 10⁻⁴`, and `e(Q + 10) = e(Q) / 10`
   for every score `Q`;
3. Sanger FASTQ files, whose encoding Illumina CASAVA 1.8 uses (Zhang et al. 2014, Section 2.1),
   store a score `Q` from `0` to `93` as the printable ASCII character with code `Q + 33`, from
   `!` (code `33`) to `~` (code `126`): for `Q ≤ 93`, the character `Char.ofNat (Q + 33)` has code
   `Q + 33` and lies between `!` and `~`;
4. the score `e ↦ Q(e)` is strictly decreasing on `(0, 1]`.

Here `log₁₀` is `Real.logb 10` and `10 ^ x` is `Real.rpow`.
