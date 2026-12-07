# Immune Rate

The right-hand side of the weak form of the equation for `r`, at a state `(S, I, r)` with
outflow `Λ` at `zmin` and test function `f`:
`B f(zmax) - Λ f(zmin) - ∫ g f' r - d ∫ f r + β (I / N) ∫ f(z) (G(z) - r(z)) dz`, with
`G(z) = ∫_{zmin}^{z} p(z, v) r(v) dv` (`boostGain`), `B = boundaryInflow P S I r` and
`N = totalPopulation P S I r`. For `f = 1` and `Λ = g(zmin) r(zmin)` it is the right-hand side of
the equation (5) for `R'` in Barbarossa and Röst (2015), Section 2.3.
