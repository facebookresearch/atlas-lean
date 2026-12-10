# Exact binary-witness correctness

For a normalized real prior `p` with
`∀ r, p.weights r = (D.prior r : ℝ)` at every report, and any charge weights `w`,
`D.searchPaymentFree k = true` iff there exists a rule `f` that is binary, payment-free and
feasible for `D.allowR`, `D.valueR` and `D.outsideR`, with real objective at least the threshold:
`(k : ℝ) ≤ objective p D.scoreR w f`. Both zero charges and pointwise prior agreement are part
of this equivalence; normalization alone is not enough.
