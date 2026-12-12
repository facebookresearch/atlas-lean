# Staying below a threshold on `(0, ∞)`

If `f` has derivative `f'(t)` at every
`t ≥ 0`, `f(0) ≤ c`, and `f'(t) ≤ L (f(t) - c)` at every `t ≥ 0` with `c < f(t) ≤ c + 1`,
then `f(t) ≤ c` for every `t ≥ 0`.

## Sources

- written for the admissibility bound of G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Proposition 1; it is `le_of_deriv_le_mul_sub` on every `[0, t]`.
