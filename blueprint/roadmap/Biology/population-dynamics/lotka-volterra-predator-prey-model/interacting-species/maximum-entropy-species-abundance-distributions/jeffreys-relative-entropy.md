# Jeffreys Relative Entropy

The relative entropy, in nats, of `p` with respect to the Jeffreys reference weights
`Pπ(k + 1) = c / (k + 1)` (`c > 0`): `-∑' k, p k * log (p k / (c / (k + 1)))`, the source's
`ΔH` of Eq. (10) with `Pπ(n) = c / n`. It is minus a Kullback–Leibler divergence, so larger
means closer to the reference. The weights are improper: their total mass is infinite. A zero
probability contributes zero. The series converges absolutely for every abundance distribution
with finite mean (`logSeries_maximizes_relativeEntropy`); `∑'` gives `0` for a series that
does not converge absolutely.
