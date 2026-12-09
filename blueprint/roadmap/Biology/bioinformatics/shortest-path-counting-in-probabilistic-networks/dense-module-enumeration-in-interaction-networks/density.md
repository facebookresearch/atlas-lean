# Density of a module of an interaction network

For weights `W : V → V → ℝ` on the
linearly ordered nodes `V` and a module `U : Finset V`, `density W U = 1` if `U` has one node, and
otherwise `density W U = (∑_{i, j ∈ U, i < j} W i j) / C(|U|, 2)`: the sum of `W i j` over the
pairs of nodes `i < j` of `U`, one for each 2-element subset of `U`, divided by the number
`C(|U|, 2)` of these subsets. For `U = ∅` this is `0 / 0 = 0`, by the convention `x / 0 = 0`.

## Sources

- E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009), 933–940, Section 2.1, Eq. (1) and the convention `ρ_W(U) = 1` for `|U| = 1`.
