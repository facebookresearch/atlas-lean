# Jin Four Low

The rational function `Σ_{i=0}^{2} Aᵢ / (t + rᵢ)` with `r₀ = 1`, `r₁ = 1688063 / 2213125`,
`r₂ = 297693 / 193100`, `A₀ = 984796785925 / 54917809766`,
`A₁ = -1398542477521541417 / 174775736790655150` and
`A₂ = -345727658664331812 / 34815542999007725`: for `t > 0` it is
`(e₂ t + e₃) / ((t + 1)(t + r₁)(t + r₂))`, where `e₂ = r₁ + r₂ + r₁ r₂` and `e₃ = r₁ r₂`
(`jinFourLow_eq`). It is defined for every real `t`: each summand whose denominator is zero is
assigned the value zero, and the other summands are kept, so at `t = -1` the value is
`A₁ / (r₁ - 1) + A₂ / (r₂ - 1)`. For `v₃ = 0.7231 < t < v₂ = 0.9700` it is the tail
`P(t < secondHighestBid)` of the four-buyer instance (`jinFour_secondTail_low`); it is not the
tail at `t = 1/2` (the last buyer, of value `v₃`, then always exceeds `t`) or at `t = v₂`.
