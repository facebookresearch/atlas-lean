# Global attractivity of the disease-free equilibrium

Let the parameters be admissible
(`Params.Admissible`) with `β₀, β₁, β₂ ≤ 𝒟₀` (`Params.D₀`), and let `(S₀, S₁, S₂, Z, I)` be a
solution (`Params.IsSolution`) whose components are nonnegative at every `t ≥ 0` and whose
initial state with history `I` lies in `𝒳_u` (`Params.InPhaseSet`). Then, as `t → ∞`,
`S₀(t) → B / μ` and `S₁(t), S₂(t), Z(t), I(t) → 0`: the solution converges to the disease-free
equilibrium `E⁰ = (B / μ, 0, 0, 0, 0)`.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.1 (second statement), and its proof in Section 3 from Lemma 3.2.
