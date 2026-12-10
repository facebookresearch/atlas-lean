# Discounted cost of a state–activity law in the presymptomatic-spread mean-field game

For agent parameters `m`, an activity-reward process `α` and state and activity weights `ρ`,
`μ`, the cost is `∫_{(0,∞)} e^{-γt} (∑_{x ∈ {s,a,i}} (c^h(x) ρ_t(x) + (c^a(x) - α_t) μ_t(x))`
`+ λ^{AR} φ(r) ρ_t(a) + (λ^{IR} φ(r) + λ^{ID} φ(d)) ρ_t(i)) dt + ρ_0(r) φ(r) + ρ_0(d) φ(d)`, with
the health cost `c^h(s) = 0` and `c^h(a)`, `c^h(i)` from `m`, and the altruistic costs
`c^a(s) = 0`, `c^a(a) = c^a(i) = 1`. The integral over `(0, ∞)` is the Bochner integral, `0` when
the integrand is not integrable.

## Sources

- Olmez et al., arXiv:2111.10422v1, Section II.A and Fig. 1(b), and arXiv:2206.02222v1, Section II.A and Fig. 1(b) (the cost `J`, the running cost `c`, the cost tables and the stopping time `T`). Not stated in the cited sources, whose Fig. 1(b) fixes `c^h(a) = 0` and `c^h(i) = 1`: the general health costs `c^h(a)`, `c^h(i)`.
