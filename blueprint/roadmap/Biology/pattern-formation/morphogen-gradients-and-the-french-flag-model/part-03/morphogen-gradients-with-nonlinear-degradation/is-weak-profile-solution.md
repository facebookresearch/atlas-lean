# Is Weak Profile Solution

Weak solutions of the profile equation: `φ` in `H¹_loc(ℝ)` (so `φ` and its
weak derivative `g` are in `L²_loc(ℝ)`) satisfying the Euler–Lagrange equation
`∫ g ψ' dμ = ∫ N(φ) ψ dμ` for every test function `ψ`. The source
characterizes the weak form as the vanishing of the Fréchet derivative of
the energy `E[φ] = ∫ {φ'² / 2 + ...} dμ`; since `(ρ φ')' = ρ (φ'' + A φ')`
with `A = ρ' / ρ`, integration by parts gives this weak equation. Global
weighted integrability is not required here: since `ρ` diverges at `-∞`,
a profile with `φ → 1` at `-∞` is not in `L²(μ)`; the source fixes the
integrability class only through `φ - η ∈ H¹(ℝ, dμ)` (see
`IsAdmissibleProfile`).
