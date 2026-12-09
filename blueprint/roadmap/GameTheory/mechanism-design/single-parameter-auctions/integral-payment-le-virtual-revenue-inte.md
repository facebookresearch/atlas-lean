# Per-bidder upper bound, standard reading

Let bidder `i`'s law `ν i` be a regular
probability law on `[0, ∞)`, let `p` be measurable with values in `[0, 1]`, and let `x · i` be
integrable for `Measure.pi ν`. If the interim rules of bidder `i` are incentive compatible on every
`[0, b]` (all types and reports in `[0, ∞)`) and individually rational at type `0`, then bidder
`i`'s expected payment is at most `limitAtZero (revenueCurve (ν i))` plus
`∫_{(0, 1]} rightSlope (revenueCurve (ν i)) q · interimAlloc … i (quantilePrice (ν i) q) dq`.
