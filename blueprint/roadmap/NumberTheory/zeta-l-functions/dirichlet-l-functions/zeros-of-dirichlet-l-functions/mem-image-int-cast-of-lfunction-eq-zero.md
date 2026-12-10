# Zeros of a primitive Dirichlet `L`-function with `re s ≤ 0`

Let `χ` be a primitive
Dirichlet character modulo `q` with `NeZero q`, and let `s : ℂ` satisfy
`DirichletCharacter.LFunction χ s = 0` and `s.re ≤ 0`. Then `s` is the cast of an integer in
`{-2 * (n + 1) | n : ℕ}` if `q = 1`, in `{-2 * n - 1 | n : ℕ}` if `q ≠ 1` and `χ` is odd, and in
`{-2 * n | n : ℕ}` otherwise.

Proved from Mathlib's `DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos` and the zeros of
the archimedean Gamma factor, `DirichletCharacter.gammaFactor_eq_zero_iff_of_even` and
`DirichletCharacter.gammaFactor_eq_zero_iff_of_odd`.
