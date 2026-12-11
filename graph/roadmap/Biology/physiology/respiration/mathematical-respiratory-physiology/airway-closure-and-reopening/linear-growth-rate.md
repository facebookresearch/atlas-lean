# Linear Growth Rate

Selected linear growth rate of the viscoelastic airway film model at Weissenberg number `We`,
solvent viscosity fraction `μs` and wave number `k`, for any real arguments. With
`s = waveNumberFactor k = k ^ 2 * (1 - k ^ 2)`, it is the Maxwell formula `s / (3 - We * s)` when
`μs = 0`, and otherwise the plus-square-root branch
`(-(3 - s * We) + √((3 - s * We) ^ 2 + 12 * (We * μs) * s)) / (6 * (We * μs))`.
The definition is total: where the quantity under the root is negative, `Real.sqrt` gives `0`,
and where a denominator vanishes, the division gives `0`; `linear_growth_rate` states the domains
on which the formulas are asserted. Halpern, Fujioka and Grotberg (2010), Section 4,
Equations (37) (for `λ₂ = We * μs ≠ 0`) and (38) (the Maxwell case `λ₂ = 0`).
