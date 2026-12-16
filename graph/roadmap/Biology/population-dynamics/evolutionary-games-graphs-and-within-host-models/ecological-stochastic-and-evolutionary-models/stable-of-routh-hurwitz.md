# Local stability under the Routh–Hurwitz conditions

Let `E = (S, I, P)` be an equilibrium
of the dual-fear SIP model with `S > 0` and `P ≥ 0` (such as the predator-free equilibrium `E₂`,
the infection-free equilibrium `E₃` or the coexistence equilibrium `E₄`), and write the
characteristic polynomial of the Jacobian matrix `J(E)` as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`. If
`Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₁ Ψ₂ > Ψ₃`, then `E` is locally exponentially stable (in particular
Lyapunov stable and attracting the solutions that start near it), and every state near `E` is the
initial state of a solution on `[0, ∞)`.

The source's version: `E₂` is locally asymptotically stable when `A₃₃ < 0`, `A₁₁ < 0` and
`A₁₂ A₂₁ < 0`, `E₃` when `B₂₂ < 0`, `B₁₁ + B₃₃ < 0` and `B₁₁ B₃₃ - B₁₃ B₃₁ > 0`, where `Aᵢⱼ` and
`Bᵢⱼ` are the entries of the Jacobian matrices at `E₂` and `E₃`, and `E₄` when `Ψ₁ > 0`, `Ψ₃ > 0`
and `Ψ₁ Ψ₂ > Ψ₃`. Through the factorizations `(λ - A₃₃)(λ² - A₁₁ λ - A₁₂ A₂₁)` and
`(λ - B₂₂)(λ² - (B₁₁ + B₃₃) λ + B₁₁ B₃₃ - B₁₃ B₃₁)` of the characteristic polynomials at `E₂` and
`E₃`, the first two sets of conditions are equivalent to the Routh–Hurwitz conditions there.

## Sources

- Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772v1, Theorems 4.2, 4.3 and 4.4; obtained here for every such equilibrium from the Routh–Hurwitz test for real `3 × 3` matrices and Lyapunov's indirect method for vector fields that are `C¹` near the equilibrium.
