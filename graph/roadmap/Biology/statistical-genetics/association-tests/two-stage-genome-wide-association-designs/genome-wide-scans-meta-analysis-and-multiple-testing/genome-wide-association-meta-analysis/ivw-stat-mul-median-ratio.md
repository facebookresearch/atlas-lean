# Genome-wide genomic control of a meta-analysis

Let `n` studies report, at each marker
`j` of a finite set `s`, variances `v_ij` and effect estimates `β̂_ij` (already corrected study
by study, or not). The inverse-variance fixed-effects meta-analysis of marker `j` has combined
estimate `B_j = ∑ᵢ w_ij · β̂_ij`, with the weights `w_ij = v_ij⁻¹ / ∑ₗ v_lj⁻¹`, combined
variance `V_j = (∑ᵢ v_ij⁻¹)⁻¹` and statistic `X_j² = B_j² / V_j`. Let
`λ̂ = median(X_j² : j ∈ s) / m₁` be the median ratio of the meta-analysis statistics, with the
midpoint median and `m₁ = (Φ⁻¹(3/4))²`, and suppose `λ̂ ≠ 0`. Then for every marker `j`,
dividing `X_j²` by `λ̂` is the same as inflating every study's variance by `λ̂`: the
meta-analysis of the variances `λ̂ · v_ij` has the same weights, hence the same combined estimate
`B_j`, the combined variance `λ̂ · V_j`, and the statistic `X_j² / λ̂`. Moreover the corrected
statistics `X_j² / λ̂` have median ratio `1`.
