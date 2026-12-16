# Socially structured SIR model with contact control

The densities `s, i, r` of
susceptible, infected and recovered individuals with social feature `a ∈ Λ` solve, at every time
`t ≥ 0`,

`∂ₜ s(a, t) = -s(a, t) ∫_Λ (β(a, a_*) - u(a, a_*, t)) i(a_*, t) da_*`,
`∂ₜ i(a, t) = s(a, t) ∫_Λ (β(a, a_*) - u(a, a_*, t)) i(a_*, t) da_* - γ(a) i(a, t)` and
`∂ₜ r(a, t) = γ(a) i(a, t)`,

with interaction kernel `β`, recovery rate `γ` and contact-reduction control `u` (derivatives in
the sense of `HasDerivAt`, two-sided also at `t = 0`).

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (6).
