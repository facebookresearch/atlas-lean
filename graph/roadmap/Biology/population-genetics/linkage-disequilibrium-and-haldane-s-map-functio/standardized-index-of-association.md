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
