# Rotation eq input masked

Equivalently one may mask *before* substituting (Equation (2)). For `i < D`, pull the
output mask back by `i` logical rotations: apply `u^i` to the selected input slots and
`u^(i-D)` to the complementary slots. The slot and plaintext rings here are commutative.
