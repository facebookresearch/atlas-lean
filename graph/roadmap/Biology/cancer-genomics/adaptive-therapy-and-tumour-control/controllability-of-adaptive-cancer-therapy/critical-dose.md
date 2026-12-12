# Critical dose

`a⋆(u) = (b₀'(u) c(u) - b₀(u) c'(u)) / (b₁'(u) c(u) - b₁(u) c'(u))` (`0`
where the denominator vanishes, by Lean's convention). Under `Model.Hypotheses` the denominator is
negative (by H2, H3 and `c > 0`), and `a⋆(u)` is the dose at which `u` is a critical point of the
landscape `h(·, a)`: `∂ᵤ h(u, a) = 0` exactly when `a = a⋆(u)`.
