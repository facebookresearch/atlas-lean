# Empirical CE iff bounded internal regret

After `T ≥ 1` rounds, the empirical
distribution of a history is an `ε`-correlated equilibrium in the one-switch model iff, for every
player `i`, the internal regret `Regret.internalRegret` of the point masses at `i`'s realized
actions against its counterfactual losses is at most `T ε`.
