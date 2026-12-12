# Selection gradient on pathogen virulence in the host–pathogen model

`g₂(x₁, x₂) = ∂f₂/∂y₂`
at `y₂ = x₂`: the `fitnessGradient` of the pathogen invasion fitness, the host trait `x₁` held fixed
(a derivative that does not exist is read as `0`).

Yang, Ma and Zu's version (equation (7)): `g₂(x₁, x₂) = -β'(x₁ - x₂) S*(x₁, x₂) - α'(x₂)`, for
differentiable rates.

## Sources

- Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version (PMC9309463): equation (7).
