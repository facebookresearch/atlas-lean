# The CDF form when no law has an atom at the price

Let finitely many bidders `ι` have
independent values with probability laws `μ i` on `ℝ` (profile law `Measure.pi μ`). If no `μ i`
has an atom at the common price `p` (atoms elsewhere are allowed), the expected receipt is
`p * (1 - ∏ i, F i p)`, where `F i = ProbabilityTheory.cdf (μ i)` is the right-continuous CDF,
`F i p = μ i ((-∞, p])`. With an atom at `p` this form can be wrong: a single bidder whose value
is `p` almost surely buys, while `1 - F p = 0`.
