# Event rates with `N` tracked types

A state `z : Fin (N + 1) → ℕ` has `z i` cells of type
`i`. An event `(k, i)` of kind `k : Fin 3` at type `i` has rate `α_i z_i` for a division
(`k = 0`), `β_i z_i` for a death (`k = 1`) and `ν_i z_i` for a mutation (`k = 2`).

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1) (all cells behave independently).
