# Adaptive dynamics of memory-n strategies

For stage payoffs `R, S, T, P` and a vector `p`
indexed by histories, the adaptive dynamics vector field has component `h` equal to the local
fitness gradient (`fitnessGradient`) at `x = p_h` of the invasion fitness
`s(x, y) = A(p[h ↦ y], p[h ↦ x]) - A(p[h ↦ x], p[h ↦ x])`, where `A = longRunPayoff R S T P` and
`p[h ↦ y]` is `p` with the coordinate `h` replaced by `y`. The derivative in `fitnessGradient` is
`deriv`, which is `0` where the derivative does not exist, and `A` follows the conventions of
`longRunPayoff`.

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (6) (memory one) and Methods, "Extensions of the invariance result" (memory `n`); writing each component as the fitness gradient of a one-coordinate invasion fitness is this definition's.
