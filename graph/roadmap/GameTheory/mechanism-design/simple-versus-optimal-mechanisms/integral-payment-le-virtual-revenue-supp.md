# Payment is at most virtual revenue, truthfulness on a carrier

Let `μ` be a probability
law with `μ (Iio 0) = 0` whose curve `R` is concave on `(0, 1]`, and let `S` satisfy
`μ Sᶜ = 0`. If no type in `S` gains by reporting an element of `S`, every type in `S` has
nonnegative truthful utility, `Q ∈ [0, 1]` on `S`, and `P` is integrable under `μ`, then
`∫ P dμ ≤ r₀ · X₀ + ∫_{(0, 1]} R'(q) X(q) dq`. Incentive compatibility is required only for the
type and report pairs in `S × S`. Here `R = revenueCurve μ`, `r₀` is its right limit at zero
(not necessarily `R(0)`), and `R'` is its right slope. For each level `u ∈ (0, 1]`, write
`L(u) = μ.real {t | u < Q(max(t, 0))}`. The quantile allocation `X(q)` is the Lebesgue measure
of those levels with `L(u) > q`; `X₀` is the measure of those with `L(u) > 0`, the levels
exceeded with positive probability.
