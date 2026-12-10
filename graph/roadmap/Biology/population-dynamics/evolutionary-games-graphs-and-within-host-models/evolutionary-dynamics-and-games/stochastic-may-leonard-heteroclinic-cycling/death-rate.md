# Death rate of species `i` in the stochastic May–Leonard models

For a death rate `d`,
competition coefficients `α`, `β`, a system size `Ω`, a state `x ∈ ℕ³` and a species `i`, the
number `x_i (d + (x_i - 1 + α x_{i+1} + β x_{i+2}) / Ω)`. Lean's `x / 0 = 0` applies when
`Ω = 0`.

## Sources

- N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Appendix B, Eq. (B1), where it is the rate at which species `i` loses individuals at the state `x`.
