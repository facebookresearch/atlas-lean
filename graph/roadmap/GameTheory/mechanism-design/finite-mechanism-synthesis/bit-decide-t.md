# Bit Decide T

The bit-level decision procedure. On every binary instance it computes the rows as in
`bitMechanismT`, the raw weighted sum of the prior entries times the chosen row sums with
`weightedSumQT`, and the raw cross-multiplied comparison `leQT` of the threshold with that sum.
When every denominator is positive, the answer is the rational comparison
`threshold ≤ ∑ θ, prior θ * (u θ (o θ) + v (o θ))` at the chosen outcomes (`bitDecideT_ret`); this
needs no sign condition and no normalization of the weights. With nonnegative weights it also
answers the economic question whether some nonmanipulable deterministic mechanism reaches the
threshold (`bitDecideT_eq_true_iff`); weights summing to one make that score an expectation.
