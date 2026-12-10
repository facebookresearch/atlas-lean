# Staying below a threshold on `(0, T)`

If `f` has derivative `f'(t)` at every
`t ∈ [0, T]`, `f(0) ≤ c`, and `f'(t) ≤ L (f(t) - c)` at every `t ∈ [0, T)` with
`c < f(t) ≤ c + 1`, then `f(t) ≤ c` for every `t ∈ [0, T]`.

## Sources

- written for the admissibility bound of G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Proposition 1; the barriers `c + ε e^{K t}` are compared with `f` by Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'`.
