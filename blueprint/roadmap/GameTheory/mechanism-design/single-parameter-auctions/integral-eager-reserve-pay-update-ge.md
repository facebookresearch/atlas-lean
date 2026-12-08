# Lower bound against fixed rivals

Let every reserve be nonnegative, let `ν` be a
probability law of bidder `i`'s value with no mass on negative values that is `IsRegular`, and let
`quantilePrice ν 1 ≤ r i`. For fixed rival bids `b`, with `s = ν.real (winSet r b i)` the
winning probability and `R = revenueCurve ν`,
`limitAtZero R + ∫_0^s rightSlope R ≤ ∫ z, payᵢ (Function.update b i z) ∂ν`, the expected payment
of bidder `i` against `b`. The endpoint term `limitAtZero R` can supply the whole bound.
