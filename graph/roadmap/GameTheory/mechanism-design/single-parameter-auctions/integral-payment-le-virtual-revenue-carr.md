# Per-bidder upper bound, carrier reading

Let bidder `i`'s law `ν i` be a regular probability
law on `[0, ∞)`, let `p` be measurable with values in `[0, 1]`, let `x · i` be integrable for
`Measure.pi ν`, and let `S` satisfy `ν i Sᶜ = 0`. If no type in `S` gains by reporting another type
of `S` and truthful interim utility is nonnegative on `S`, then bidder `i`'s expected payment is
at most `limitAtZero (revenueCurve (ν i))` plus
`∫_{(0, 1]} rightSlope (revenueCurve (ν i)) q · interimAlloc … i (quantilePrice (ν i) q) dq`.
