# Bias correction, sign and selection of the proportion of familial relative risk explained

Let `V` be a finite set of variants with allele frequencies `0 < p_i < 1`, and let the estimates
`β̂_i = βhat i` of their per-allele log effects `β_i`, `i ∈ V`, be square-integrable random
variables on one probability space with mean `β_i` and variance `τ_i²` (standard error `τ_i`).
Write `Π̂(V) = proportionExplained p β̂ τ λ V` and `E` for the mean. Then:
1. `E[β̂_i²] = β_i² + τ_i²`, so `E[β̂_i²] / β_i² = 1 + (τ_i / β_i)²` when `β_i ≠ 0`, and the
   uncorrected sum has mean
   `E[∑_{i ∈ V} p_i · (1 - p_i) · β̂_i²] = ∑_{i ∈ V} p_i · (1 - p_i) · β_i² +
   ∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`: it overstates `∑_{i ∈ V} p_i · (1 - p_i) · β_i²`, each
   term by the relative amount `(τ_i / β_i)²`, largest for effects small against their standard
   errors;
2. the corrected numerator has mean
   `E[∑_{i ∈ V} p_i · (1 - p_i) · (β̂_i² - τ_i²)] = ∑_{i ∈ V} p_i · (1 - p_i) · β_i²`, and for
   every real `λ`, `E[Π̂(V)] = (∑_{i ∈ V} p_i · (1 - p_i) · β_i²) / ln λ` (both are `0` when
   `ln λ = 0`, as `x / 0 = 0`);
3. for `λ > 1`, at every value `b` of the estimates, `Π̂(V) < 0` exactly when
   `∑_{i ∈ V} p_i · (1 - p_i) · b_i² < ∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`; and for nonempty `V` the
   values of `Π̂(V)` over all `b` are exactly the reals at least
   `-(∑_{i ∈ V} p_i · (1 - p_i) · τ_i²) / ln λ`, so some exceed `1`, and some are negative once
   `τ_i ≠ 0` for some `i ∈ V`;
4. for `λ > 1`, measurable estimates and real thresholds `c_i`, the variants
   `S = {i ∈ V | β̂_i² > c_i}` selected by the same data (a test `|β̂_i| / τ_i > z` with `z ≥ 0`
   and `τ_i > 0` is `c_i = z² · τ_i²`) have
   `E[(∑_{i ∈ S} p_i · (1 - p_i) · β_i²) / ln λ] ≤ E[Π̂(S)]`, strictly when some `i ∈ V` is
   selected with probability strictly between `0` and `1`: the estimate inherits the winner's curse.

## Sources

- K. Michailidou et al., Nature 551 (2017), Methods, give `Π̂` with the correction `-τ_i²`; these properties are derived here.
