# Monotone Trial CDFEntropy Data

Four operations on measurable nondecreasing trial functions `[0,1] → [0,1]`, with their
defining equations.
For uniform interval measure `U`, the real tail is `aₘ(t) = ∫_{[t,1]} m(s) dU(s)`.
The entropy is half the integral over `U` of `(ofReal (aₘ(t)))⁻¹ - (ofReal (1-t))⁻¹`
in the extended nonnegative reals, with truncated subtraction and `0⁻¹ = ∞`; no positive-tail
assumption is made. For any `k+1` sites `qᵢ ∈ [0,1]` and positive real weights `wᵢ` summing
to one, the step trial at `t` is the sum of `wᵢ` over `qᵢ ≤ t`. For any trial function `q`,
the quantile trial at `t ∈ [0,1]` is the real CDF at `t` of the pushforward of `U` by `q`.
