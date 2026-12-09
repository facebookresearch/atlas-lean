# Rational DBMPath Weight

For `p = [p₀, …, pᵣ]`, the weight is the sum of the consecutive entries
`m pₜ pₜ₊₁` for `t < r`, namely `(p.zipWith m p.tail).sum`, in `WithTop ℚ`.
It is `0` for empty and singleton lists, and `⊤` if any consecutive entry is `⊤`.
