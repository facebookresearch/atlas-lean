# Adaptive dynamics of memory-one strategies

For stage payoffs `R, S, T, P` and a vector
`p = (p_CC, p_CD, p_DC, p_DD)` (`p 0, …, p 3`), the adaptive dynamics vector field has component
`k` equal to the local fitness gradient (`fitnessGradient`) at `x = p_k` of the invasion fitness
`s(x, y) = A(p[k ↦ y], p[k ↦ x]) - A(p[k ↦ x], p[k ↦ x])`, where `A = longRunPayoff R S T P` and
`p[k ↦ y]` is `p` with the coordinate `k` replaced by `y`. The derivative in `fitnessGradient` is
`deriv`, which is `0` where the derivative does not exist, and `A` follows the conventions of
`longRunPayoff`.

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (6); writing each component as the fitness gradient of a one-coordinate invasion fitness is this definition's.
