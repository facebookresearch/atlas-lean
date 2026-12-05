# Yule Family Mass

The one-day family-size mass of a single founder: `p * (1 - p) ^ (k - 1)` for `k ≥ 1`
(and `0` at `0`), where `p = exp (-r * σ)` is the Yule parameter at the stopping time. This is
the geometric law with mean `γ` of the source's Lemma A.3 under its stopping rule 2. The
source's end-of-day size is the sum of `N` independent copies, hence negative binomial with
parameters `N` and `1 / γ`.
