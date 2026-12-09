# Real DBMPath Weight

For `p = [p₀, …, pᵣ]`, the weight is `(p.zipWith m p.tail).sum`: the sum
of the consecutive entries `m pₜ pₜ₊₁` for `t < r` in `WithTop ℝ`.
It is `0` for empty and singleton lists, and `⊤` if any consecutive entry is `⊤`.
