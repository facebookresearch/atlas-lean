# Immunity-age reinfection model: distance between states

The distance
`|S - S'| + |E - E'| + |A - A'| + |I - I'| + ‖r - r'‖` of two states, with values in `[0, ∞]`,
where `‖r - r'‖ = eLpNorm (r - r') 1` is Mathlib's `L¹` seminorm, on `(0, ∞)`, of the difference
of their densities: the distance of the source's state space `ℝ⁴ × L¹(0, ∞)`.

## Sources

- S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint arXiv:2406.01957), §2.
