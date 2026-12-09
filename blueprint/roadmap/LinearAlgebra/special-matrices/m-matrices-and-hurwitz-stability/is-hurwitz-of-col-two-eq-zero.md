# Hurwitz criterion for a `3 × 3` matrix with a decoupled last coordinate

A real `3 × 3`
matrix `J` with `J 0 2 = J 1 2 = 0` is Hurwitz (`Matrix.IsHurwitz`) when `J 2 2 < 0` and its upper
left `2 × 2` block has negative trace, `J 0 0 + J 1 1 < 0`, and positive determinant,
`J 0 0 * J 1 1 - J 0 1 * J 1 0 > 0`.

## Sources

- standard. The proof expands `det (z - J)` along its last column and applies the Routh–Hurwitz criterion for a monic quadratic.
