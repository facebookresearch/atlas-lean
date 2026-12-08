/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Set.Card

/-! # Quadratic endemic-equilibrium condition for backward bifurcation -/

@[expose] public section

namespace WantedExt.Biology.QuadraticEndemicEquilibriumWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Suppose endemic equilibria correspond bijectively, through their strictly positive
force of infection, to the positive roots of `b₀ λ² + b₁ λ + b₂`, where `b₀ > 0` and
`b₂` has the sign of `1 - R0 F V`, including equality. There is one endemic equilibrium
when `R₀ > 1`, or when `b₁ < 0` and either `b₂ = 0` or the discriminant is zero; there
are two when `R₀ < 1`, `b₁ < 0` and the discriminant is positive; otherwise there are
none. In particular, `b₁ ≥ 0` excludes endemic equilibria for `R₀ ≤ 1`.

The assumed disease-free equilibrium has zero force of infection. In the two-equilibrium
case it coexists with both endemic equilibria below `R₀ = 1`. When `b₂ > 0`, `b₁ < 0`
and the discriminant vanishes, the sole endemic equilibrium has force `-b₁ / (2 b₀)`,
a positive double root. The equation `b₁² = 4 b₀ b₂` describes this boundary below
`R₀ = 1`; in the source models it determines the critical value `R₀ᶜ`. Existence of
a critical value for an arbitrary parameter family is not assumed or asserted.
Counts are of distinct equilibria, and a zero root is excluded from the endemic set.

Sources: M. A. Khan, A. Atangana, E. Alzahrani and Fatmawati, "The dynamics of COVID-19
with quarantined and isolation", Advances in Difference Equations (2020) 425, Theorem 2,
https://doi.org/10.1186/s13662-020-02882-9;
M. A. Aba Oud et al., "A fractional order mathematical model for COVID-19 dynamics with
quarantine, isolation, and environmental viral load", Advances in Difference Equations
(2021) 106, Theorem 3, https://doi.org/10.1186/s13662-021-03265-4;
Z.-H. Shen et al., "Mathematical modeling and optimal control of the COVID-19 dynamics",
Results in Physics 31 (2021) 105028, Theorems 3–5,
https://doi.org/10.1016/j.rinp.2021.105028. -/
public theorem_wanted endemic_equilibrium_classification
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (F V : Matrix ι ι ℝ) (equilibrium : E → Prop) (force : E → ℝ)
    (dfe : E) (hdfe : equilibrium dfe ∧ force dfe = 0)
    (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₂_neg : b₂ < 0 ↔ 1 < R0 F V)
    (hb₂_zero : b₂ = 0 ↔ R0 F V = 1)
    (hb₂_pos : 0 < b₂ ↔ R0 F V < 1)
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hinjective : ∀ e e', equilibrium e → 0 < force e →
      equilibrium e' → 0 < force e' → force e = force e' → e = e')
    (hsurjective : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 →
      ∃ e, equilibrium e ∧ force e = x) :
    let endemic : Set E := {e | equilibrium e ∧ 0 < force e}
    let r₀ := R0 F V
    let Δ := discrim b₀ b₁ b₂
    (1 < r₀ → endemic.encard = 1) ∧
    (b₁ < 0 ∧ (b₂ = 0 ∨ Δ = 0) → endemic.encard = 1) ∧
    (r₀ < 1 ∧ b₁ < 0 ∧ 0 < Δ → endemic.encard = 2 ∧ dfe ∉ endemic) ∧
    (¬ (1 < r₀ ∨ (b₁ < 0 ∧ (b₂ = 0 ∨ Δ = 0)) ∨
      (r₀ < 1 ∧ b₁ < 0 ∧ 0 < Δ)) → endemic.encard = 0) ∧
    (0 ≤ b₁ ∧ r₀ ≤ 1 → endemic.encard = 0) ∧
    (0 < b₂ ∧ b₁ < 0 ∧ Δ = 0 →
      r₀ < 1 ∧ 0 < -b₁ / (2 * b₀) ∧ endemic.encard = 1 ∧
      (∀ e ∈ endemic, force e = -b₁ / (2 * b₀)) ∧
      (∀ x : ℝ, b₀ * x ^ 2 + b₁ * x + b₂ =
        b₀ * (x - (-b₁ / (2 * b₀))) ^ 2)) ∧
    (Δ = 0 ↔ b₁ ^ 2 = 4 * b₀ * b₂)

end WantedExt.Biology.QuadraticEndemicEquilibriumWanted
