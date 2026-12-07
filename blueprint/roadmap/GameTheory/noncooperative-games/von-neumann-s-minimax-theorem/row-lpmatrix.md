# Row LPMatrix

The constraint matrix `B` of the row player's linear program in the native form
`max {c ⬝ᵥ x | x ≥ 0, B *ᵥ x ≤ b}`. Variables `x = (p, r, s)` are indexed by `Fin (m + 2)`:
`p i` at `Fin.castAdd 2 i`, and `r`, `s` at `Fin.natAdd m 0`, `Fin.natAdd m 1`. Constraints are
indexed by `Fin (n + 2)`: for each column `j` the row `-(∑ i, p i * A i j) + r - s ≤ 0`, then
`∑ i, p i ≤ 1` and `-∑ i, p i ≤ -1`.
