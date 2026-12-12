# Linear neutrality tests have variance one under Kingman's coalescent

With the
hypotheses of `SFSCovariance.variance_thetaWeighted_kingman` (a probability measure, measurable
Kingman holding times, an independent random-joining history `τ` measurable for the discrete
σ-algebra, and counts with the first two conditional moments of independent Poisson counts,
`SFSCondMoments`), a mutation rate `θ > 0` and a weight `W_i ≠ 0` for some `1 ≤ i ≤ n - 1`, the
numerator has variance at least `θ ∑_i W_i² i > 0`, so `Var T_W = 1`.
