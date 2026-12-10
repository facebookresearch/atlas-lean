# Averaging estimate with explicit constants

Let `f₀` and each `f i` be Lipschitz on
`K` with constants `L₀`, `L i` and bounded in norm on `K` by `F₀`, `F i`. Let each `β i` be
`T i`-periodic with `T i > 0`, the family `β` admissible for `lo`, `hi`, and
`βstar i ∈ [lo i, hi i]`. Let `x` solve the system with modulations `β` from `x₀` and `y` solve
it with the constant modulations `βstar` from `y₀`, both with values in `K` at all times
`t ≥ 0`. Then for `0 ≤ s ≤ τ`,
`‖x s - y s‖ ≤ exp (M₀ τ) (‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) (F i + L i V τ) T i + Aᵢ F i τ))`,
where `B i = max |lo i| |hi i|`, `M₀ = L₀ + ∑ i, B i L i`, `V = F₀ + ∑ j, B j F j` and
`Aᵢ = |periodMean (T i) (β i) - βstar i|`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, proof of Theorem 1, Eqs. (13)–(15) (the constants `M₀`, `M₁`, `M₂` and Grönwall's inequality).
