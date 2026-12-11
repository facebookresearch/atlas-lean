# Z Score affine

On a nonempty finite panel, let `a k > 0` for every gene `k` and let `b k` be any offset.
Applying `u ↦ a k * u + b k` to both panel and query preserves each retained gene's positive
variance and z-score: the variance (divisor `card ι`) scales by `(a k)²`, so both numerator and
denominator of `(y k − μ) / √v` scale by `a k`.
