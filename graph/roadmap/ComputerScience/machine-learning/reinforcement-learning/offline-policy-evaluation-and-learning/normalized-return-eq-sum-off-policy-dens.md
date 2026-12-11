# Normalized Return eq sum off Policy Density Ratio

If every pair with zero data mass also has zero target occupancy, the normalized return
(`1 - γ` times the initial-mass-weighted policy value) equals the sum of the rewards weighted by
the data mass times the density ratio. If `μ` and `dataMass` are probability masses and
`M.reward s a` is the conditional mean reward at `(s, a)` under the common reward law, the
right-hand side is the expected ratio-weighted reward under the data law.
