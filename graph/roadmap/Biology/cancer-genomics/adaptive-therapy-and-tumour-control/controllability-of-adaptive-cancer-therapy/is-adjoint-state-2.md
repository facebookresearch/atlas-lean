# Adjoint state (8.13)

For a dose `R*` and state `u*`, `Φ(x, t)` (`Φ t x`) is a weak
solution of the backward adjoint problem
`Φ_t + ∇·(D ∇Φ) + (ρ − R*)(1 − 2u*) Φ = −1` in `Ω_T`, `∇Φ · n = 0`, `Φ(·, T) = 0`,
when its time reversal `Θ(x, t) = Φ(x, T − t)` is a weak solution (`IsNeumannWeakSolution`) of the
forward problem (8.14): `Θ_t − ∇·(D ∇Θ) − b Θ = 1`, `∇Θ · n = 0`, `Θ(·, 0) = 0`, with
`b(x, t) = (ρ − R*(x, T − t))(1 − 2u*(x, T − t))`.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), (8.13) and (8.14).
