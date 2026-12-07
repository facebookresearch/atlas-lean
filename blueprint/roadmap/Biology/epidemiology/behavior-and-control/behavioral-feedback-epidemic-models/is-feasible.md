# Feasible designs for the optimal endemic transmission rate

For parameters `P`, a
perturbation `Q` with choice function `C = choice Q` and a budget `c*`, a triple `(β, r, I)` is
feasible when `σ < β < β⃗ₙ` (with `β⃗ₙ = β⃗ ⊤` the rate of the last strategy), `r ≥ 0`
coordinatewise, `I ∈ [0, 1]`, `r ⬝ᵥ C(r - c̃(I)) ≤ c*`, `β = β⃗ ⬝ᵥ C(r - c̃(I))` and
`I = η (1 - σ / β)`, where `c̃ᵢ(I) = cᵢ(I) - cₙ(I)`, `σ = γ + θ`, `ω = ψ + θ` and
`η = ω / (ω + γ)`, with Lean's convention `x / 0 = 0`. The source defines the optimal endemic
transmission rate `β*`, for a budget `c* > 0`, as the least `β` over feasible triples.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Definition 1 (the constraints of the optimization problem (9)).
