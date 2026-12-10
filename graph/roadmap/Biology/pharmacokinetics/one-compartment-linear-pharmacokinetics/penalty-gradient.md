# Penalty gradient

The integrand `f₁'(x) + χ(x, t)` of the penalty term in the adjoint
equation, with `f₁'(x) = 2 (x - s₊)₊` (`hasDerivAt_ceilingPenalty`) and
`χ(x, t) = f₂'(x) = -2 (s₋ - x)₊` for `t ≥ t₀` (`hasDerivAt_floorPenalty`) and `χ(x, t) = 0` for
`t < t₀`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (10), https://doi.org/10.48550/arXiv.2407.08345.
