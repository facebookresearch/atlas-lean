# Chem Pot

The formula `Ω(1-2x) + k_B T log(x/(1-x))` for the relative chemical potential.
On `0 < x < 1`, `hasDerivAt_freeEnergy` identifies it as the derivative of `freeEnergy`.
Outside that interval the formula still uses `Real.log x = Real.log |x|` and `Real.log 0 = 0`.
In particular, `chemPot Ω k_B T 0 = Ω` and `chemPot Ω k_B T 1 = -Ω` are totalized values,
not physical crowding limits.
