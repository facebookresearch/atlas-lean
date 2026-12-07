# Solution of the adjoint system

For a strong solution `S` with control `u = (P, χ, η, C)`
and cost data `c`, a triple `(p, q, r)` with time derivatives `pt, qt, rt`, gradients
`Dp, Dr, Dpt, Drt`, Neumann Laplacians `Lp, Lr` and a terminal value `qT` of `q`, such that
`p` and `r` are backward primitives of `pt` and `rt` with terminal value `0`, `q` is a backward
primitive of `qt` with terminal value `qT`, and `τ qT = βΩ (S.terminal - φΩ)` a.e. in `Ω` (in place
of the source's `ε p(T) = 0` and `(p + τ q)(T) = βΩ (φ(T) - φΩ)`, for `ε > 0`); `Lp, Lr` are
Neumann Laplacians of `p, r` with gradients `Dp, Dr`, and `Dpt, Drt` are `L²(Q)` gradients of
`pt, rt`; `ess sup_t` of `‖p(t)‖ + ‖pt(t)‖ + ∑ᵢ ‖∂ᵢp(t)‖ + ‖Lp(t)‖`, of the same sum for `r`, and of
`‖q(t)‖` are finite (norms of `L²(Ω)`); and a.e. in `Q`

* `-(∂ₜp + τ ∂ₜq) + a q - J * q + η Δr + F''(φ) q + C σ f'(φ) r - (P σ - A) f'(φ) p =
  βQ (φ - φQ)`,
* `-ε ∂ₜp - Δp - q = 0`,
* `-∂ₜr - Δr + (B + C f(φ)) r - P f(φ) p - χ q = 0`,

with Neumann Laplacians `Lp`, `Lr` (`IsNeumannLaplacian`) in the role of `Δp`, `Δr`.

## Sources

- Rocca–Scarpa–Signori, arXiv:2009.11159, (3.70)–(3.74) and Theorem 3.4.
