# Data-dependent ERM excess-risk bound

**Data-dependent ERM excess-risk bound** (sharp form of Shalev-Shwartz and Ben-David,
Theorem 26.5(3)): for any fixed comparator `i₀ : ι`, the real-valued outer measure `.real` of the
bad sample set, where some empirical risk minimizer `ĥ` on `S` violates
`𝔼_P[F ĥ] - 𝔼_P[F i₀] ≤ 2 R(F ∘ S) + 4 (b - a) √(log (3 / δ) / (2 n))`, is at most `δ`. The bad
set need not be measurable. It assumes a probability measure, measurability of every `F i`, the
interval bound, pointwise separability, positive sample size, a positive confidence parameter and a
fixed comparator.
