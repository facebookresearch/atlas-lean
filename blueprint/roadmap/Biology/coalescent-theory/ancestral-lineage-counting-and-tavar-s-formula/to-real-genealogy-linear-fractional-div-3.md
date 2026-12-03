# The reduced tree given the number of tips

**The reduced tree given the number of tips** (Cardona-Tobón–Palau 2026, Lemmas 2.2 and 2.4).
Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, keep each tip with probability `y > 0`, and let `H` have the
tail `cppTail p r y`. Given that exactly `n = xs.length + 1` tips of generation `T` are kept, the
genealogy of the kept tips is `[T, x₁, …, x_{n-1}]`, for every `x_i ∈ [1, T]`, with probability
`∏ᵢ (P(H = xᵢ) / P(H ≤ T))`, where `P(H = x)` and `P(H ≤ T)` stand for
`cppTail p r y (x - 1) - cppTail p r y x` and `1 - cppTail p r y T`. So the node depths are i.i.d.
with the law of `H` given `H ≤ T`, a reading that this theorem does not state: it needs these
factors to be the masses of a law on `[1, T]`.
