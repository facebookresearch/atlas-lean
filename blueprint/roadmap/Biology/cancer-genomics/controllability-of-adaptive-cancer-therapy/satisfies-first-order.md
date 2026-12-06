# First-order optimality system

For a control `u`, adjoint components `p, r` and
`lam`, `lam` is a subgradient of `g` at `u` (`IsL1Subgradient`) and, for every admissible `w`,
`∬_Q [(-h p + κ lam₁ + b₃ u₁) (w₁ - u₁) + (r + κ lam₂ + b₃ u₂) (w₂ - u₂)] ≥ 0`, with
`u₁ = u 0`, `u₂ = u 1`, `lam₁ = lam 0`, `lam₂ = lam 1`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.1, Theorem 3.2, (3.20).
