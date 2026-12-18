# Swap Step

Given current assignment `σ`, chromosome `c` and eligible pair `(a,b)`, propose
`τ = swapOn σ c a b` and set `e = mismatch t x (reassign chr x τ)`. Choose `τ` with probability
`max 0 (min 1 (1 - e))` and otherwise keep `σ` (the threshold interpretation of the swap in
Zack et al. 2013, Online Methods §7).
