# Inflating the variances is dividing the statistics

Let effect estimates `β̂_j` with
variances `V_j` give the 1-df statistics `T_j = β̂_j² / V_j`, and let
`λ̂ = median(T_j : j ∈ s) / m₁` be their median ratio over the markers of a finite set `s`, with
the midpoint median and `m₁ = (Φ⁻¹(3/4))²`. For every marker `k`, dividing its statistic by `λ̂`
gives the statistic of the inflated variance, `T_k / λ̂ = β̂_k² / (λ̂ · V_k)`. The same holds for
the floored factor `max(λ̂, 1)`: `T_k / max(λ̂, 1) = β̂_k² / (max(λ̂, 1) · V_k)`, and if
`V_k ≥ 0` then `T_k / max(λ̂, 1) ≤ T_k`.
