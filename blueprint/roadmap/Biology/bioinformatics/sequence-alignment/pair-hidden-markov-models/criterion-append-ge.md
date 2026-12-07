# Superadditivity of the criterion up to a constant

Over a finite alphabet, if `0 < δ`,
all coordinates of `θ` are at least `δ`, and the rows of `π` and the laws of `θ` have total mass
`1` (`θ.IsStochastic`), then
for all sequences `x₁`, `y₁`, `x₂`, `y₂`,
`2 * log δ + θ.criterion x₁ y₁ + θ.criterion x₂ y₂ ≤ θ.criterion (x₁ ++ x₂) (y₁ ++ y₂)`.
