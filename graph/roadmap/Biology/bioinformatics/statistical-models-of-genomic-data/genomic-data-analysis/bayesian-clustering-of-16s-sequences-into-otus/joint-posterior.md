# Joint Posterior

For each `n`, place `paramPosterior D x n γ α β L U` on the states with `n + 1` clusters
and weight it by `clusterWeight r D x γ α β L U n`. Scale the sum by the inverse total weight.
This gives a probability law when `N > 0`, `r > 0`, `γ > 0`, `α > 0`, `β > 0` and
`0 < L < U`. At `r = 0` all the weights vanish and the measure is zero.
