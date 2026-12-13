# Assumptions (A1)–(A5) on the system data

`Ω` is a smooth bounded domain
(`NeumannCylinder.IsSmoothBoundedDomain`), `T > 0`, `α, β, χ > 0` (A1); `F₁` satisfies
`IsSingularPotential`, and `F₂` is `C⁵` with Lipschitz derivative (A2); `P` is `C³`, nonnegative,
with `P, P', P'', P'''` bounded on `ℝ`, and `h` is essentially bounded and nonnegative almost
everywhere on `Q` (A3); `μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)` (`MemH1On`), `φ₀` satisfies
`NeumannCylinder.MemNeumannH2` (`φ₀` and its weak partial derivatives lie in `L²(Ω)`, and
`∫_Ω L v = -∫_Ω ∇φ₀ · ∇v` for some `L ∈ L²(Ω)` and every test function `v` on `ℝ³`), and
`a ≤ φ₀ ≤ b` almost everywhere on `Ω` for some `a` and `b` with `-1 < a` and `b < 1` (A4); and
`uLow i < uHigh i` (A5).

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, assumptions (A1)–(A5), (2.2) and (2.3).
