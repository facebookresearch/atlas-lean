# Exists Unique boltzmann weight

For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
There is exactly one real `W > 0` satisfying `S(V) - S(V₀) = kB * Real.log W`, namely
`W = (V / V₀) ^ (E / (h * ν))` using `Real.rpow`. This is an analytic relative weight.
