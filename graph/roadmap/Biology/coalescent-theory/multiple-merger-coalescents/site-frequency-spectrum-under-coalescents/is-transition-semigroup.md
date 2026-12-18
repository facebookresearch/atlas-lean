# Is Transition Semigroup

`κ` is the **transition semigroup of the Λ-Fleming–Viot process**, for a finite measure
`Λ`, with mutation parameter `θ` (mutations at rate `θ / 2` per lineage, as in `generator`) and
mutation matrix `M`: for `t ≥ 0`, `κ t x` is the law at time `t` of the process started at `x`,
that is `P_t f(x) = ∫ f d(κ t x)` (Koskela, Jenkins and Spanò 2018, Section 2). It is
characterized by its generator (`generator`) on polynomials: each `κ t` (`t ≥ 0`) is a Markov
kernel, `κ 0 x = δₓ`, and for every polynomial `p` and every `x`, the moment
`t ↦ ∫ p d(κ t x)` has derivative `∫ 𝒢 p d(κ t x)` on `[0, ∞)` (Dynkin's formula for the
process, that is the Kolmogorov forward equation `P_t' = P_t 𝒢` on polynomials).

Remark, not proved here: for a finite `Λ` these conditions determine `κ t x` for `t ≥ 0`.
`𝒢` maps the polynomial functions on the simplex of degree at most `n` to themselves, so the
moments of `κ t x` of degree at most `n` solve a linear system of differential equations with
initial values the moments of `δₓ`, and the moments determine a measure on the compact
simplex. Values at `t < 0` are not constrained.
