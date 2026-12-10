# Selection gradient on host resistance in the host–pathogen model

`g₁(x₁, x₂) = ∂f₁/∂y₁` at
`y₁ = x₁`: the `fitnessGradient` of the host invasion fitness, the pathogen trait `x₂` held fixed (a
derivative that does not exist is read as `0`).

Yang, Ma and Zu's version (equation (7)): `g₁(x₁, x₂) = b'(x₁) - β'(x₁ - x₂) I*(x₁, x₂)`, for
differentiable rates.

## Sources

- Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version (PMC9309463): equation (7).
