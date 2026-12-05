# Proportion of familial relative risk explained by a set of variants

For variants `i`
with minor allele frequencies `p i`, estimates `βhat i` (written `β̂_i`) of their per-allele log
effects with standard errors `τ i`, and an overall familial relative risk `lam` (written `λ`) to
first-degree relatives, taken as an external input, the estimate of the proportion of that familial
relative risk explained by a finite set `V` of variants is
`Π̂(V) = (∑_{i ∈ V} p_i · (1 - p_i) · (β̂_i² - τ_i²)) / ln λ`, the formula of K. Michailidou et
al., Nature 551 (2017), Methods, who take `λ = 2`. The intended domain is `0 < p_i < 1` and
`λ > 1`. Here `ln λ` is `Real.log λ`, which is `ln |λ|` for `λ ≠ 0` and `0` at `λ = 0`, and
division follows the convention `x / 0 = 0`. Its mean, sign and range are in
`familialRelativeRisk_proportionExplained_estimate`.
