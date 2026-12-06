# Optimal vaccination and plasma transfusion in the SEIR model

With horizon `T > 0`, positive rates `β, γ, μ`, control bounds `0 ≤ u_max, p_max ≤ 1`, and
nonnegative initial fractions summing to `1`: the vaccination-only problem `(OC₁)` has an optimal
solution, and every optimal vaccination rate is `u* = min {max {0, (λ₄ - λ₁) s / 2}, u_max}` almost
everywhere on `[0, T]` (hence `min {max {0, -λ₁ s / 2}, u_max}` a.e. since `λ₄ ≡ 0`) for adjoints as
in `IsAdjointVacc`; the plasma-only problem `(OC₃)` has an optimal solution, and every optimal
plasma-only rate is `p* = min {max {0, (λ₄ - λ₃) r i / 2}, p_max}` almost everywhere for adjoints as
in `IsAdjointPlasma`; and the combined problem `(OC₅)` has an optimal solution, and every optimal
combined pair satisfies both projection formulas almost everywhere for adjoints as in
`IsAdjointBoth`. The formulas hold a.e. with respect to Lebesgue measure restricted to `[0, T]`, as
the source's maximality condition holds only almost everywhere; `λ₄ ≡ 0` is pointwise.

## Sources

- Couras, Area, Nieto, Silva and Torres, Section 3, the Pontryagin-principle theorem for `(OC₁)` and its stated extension to `(OC₃)` and `(OC₅)`; the plasma switching function `(λ₄ - λ₃) r i` follows from `H = -i - u² - p² + λ ⬝ f`.
