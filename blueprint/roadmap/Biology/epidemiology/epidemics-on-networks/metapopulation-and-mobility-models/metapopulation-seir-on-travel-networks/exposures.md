# Exposures

The new exposures `min(S, rounding((S/N)·k))`: the offspring count `k` scaled by the
susceptible fraction `S/N`, rounded by the supplied map and capped at `S`. The source leaves the
rounding convention unspecified.
