# Negative binomial mixture thinning on the log2 scale

For weights `w i ∈ [0, ∞]`, sizes
`φ i > 0`, log2 means `θ i` and `q ≤ 0`, thinning the mixture `∑ i, w i • NB(φ i, 2 ^ θ i)` with
probability `2 ^ q` gives `∑ i, w i • NB(φ i, 2 ^ (θ i + q))`.
