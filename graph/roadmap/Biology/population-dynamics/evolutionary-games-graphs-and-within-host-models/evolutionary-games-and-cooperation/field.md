# Density game

The vector field of the density game with growth rates `r : ι → ℝ` and
payoff matrix `A = (a_ij)`: for an abundance vector `x : ι → ℝ`,
`field r A x i = r_i x_i (1 - x_T / K_i(x))`, where `x_T = ∑_j x_j` is the total abundance and
`K_i(x) = ∑_j a_ij (x_j / x_T)` is the carrying capacity of strategy `i` (`carryingCapacity`).
The model has `r_i > 0`, `a_ij > 0` and `x` in the nonnegative orthant; the definition accepts
any real inputs, with Lean's convention `x / 0 = 0` for the quotients.

## Sources

- S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013), 26–34, Eqs. (2a)–(2b).
