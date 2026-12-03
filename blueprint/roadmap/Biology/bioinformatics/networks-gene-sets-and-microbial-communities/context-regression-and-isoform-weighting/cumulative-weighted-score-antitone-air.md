# Cumulative Weighted Score antitone air

If lists `xs` and `ys` have the same length and each corresponding pair `(s,t)` has
`s.score = t.score` and `s.air ≤ t.air`, then
`cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs`.
The pairing respects list order; no monotonicity within either list is required.
