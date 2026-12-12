# Normalized monotone valuations with diminishing marginal values are XOS

Each bundle
has a nonnegative additive clause that is bounded by `v` on every bundle and attains `v` on the
given bundle.

Proof sketch: order the goods of `S` and use their marginal values along this order, assigning
zero outside `S`. This particular clause sums to `v S` by telescoping. On any `T`, diminishing
marginal values bound its sum by `v (T ∩ S) ≤ v T`.

## Sources

- Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, Theorem 6, part 3.
