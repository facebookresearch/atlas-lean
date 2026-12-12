/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SterileInsectIntegrodifference

/-!
# Necessary conditions for the optimal sterile-insect release ratio

The page's two theorems for the integrodifference model of
`Domains.Biology.Ecology.SterileInsectIntegrodifference`: the control-to-state map is
differentiable, with a sensitivity solving the linearized equation, and an optimal release
ratio admits an adjoint state and is the projection onto `[0, r_max]` of
`(X - 1) W_t(x) / W̄(x)`, with `X` the positive root of the cubic `X³ + b X² + d = 0`.

## References

* K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease vector
  management in SIT models: an integrodifference equation approach", *Journal of Mathematical
  Biology* 78 (2019), 1821–1839, <https://doi.org/10.1007/s00285-019-01327-6>, Theorem 1 (the
  adjoint (11) and the characterization (12)–(13)) and Theorem 2 (the sensitivity
  (15)–(17)).
-/

open Filter MeasureTheory Set
open scoped Topology

open Domains.Biology.Ecology.SterileInsectIntegrodifference

@[expose] public section

namespace WantedExt.Biology.Ecology.SterileInsectIntegrodifferenceWanted

variable {X : Type*} [MeasurableSpace X]

/-- **The control-to-state map is differentiable.** For an admissible ratio and an admissible
variation, the difference quotients of the states converge pointwise to a sensitivity `ψ`,
which solves the linearization of the state equation with `ψ₀ = 0`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease
vector management in SIT models: an integrodifference equation approach", *Journal of
Mathematical Biology* 78 (2019), 1821–1839, https://doi.org/10.1007/s00285-019-01327-6,
Theorem 2 and its equations (15)–(17). -/
theorem_wanted exists_sensitivity {μ : Measure X} {Ω : Set X} {k : X → X → ℝ} {A : ℝ}
    {K Wbar : X → ℝ} {T : ℕ} {rmax : ℝ} {r l W : ℕ → X → ℝ}
    (hk : ∀ x y, 0 ≤ k x y) (hkb : ∃ k₁ : ℝ, ∀ x y, k x y ≤ k₁)
    (hWbar : ∀ x ∈ Ω, 0 < Wbar x) (hWpos : ∀ t, ∀ x ∈ Ω, 0 < W t x)
    (hr : IsAdmissibleControl Ω T rmax r) (hl : ∀ t, Measurable (l t))
    (hW : IsStateSolution μ Ω k A K Wbar T r W) :
    ∃ ψ : ℕ → X → ℝ,
      (∀ x ∈ Ω, ψ 0 x = 0) ∧
      (∀ t < T, ∀ x ∈ Ω, ψ (t + 1) x =
        (∫ y in Ω, matingFraction (r t y) (W t y) (Wbar y) * k x y *
            (A * Real.exp (-(K y * W t y)) * (1 - K y * W t y)) * ψ t y ∂μ) -
          ∫ y in Ω, (matingFraction (r t y) (W t y) (Wbar y)) ^ 2 * l t y *
            (Wbar y / W t y) * k x y * ricker A K (W t y) y ∂μ) ∧
      ∀ ε : ℕ → ℝ, ∀ V : ℕ → ℕ → X → ℝ, (∀ j, ε j ≠ 0) → Tendsto ε atTop (𝓝 0) →
        (∀ j, IsAdmissibleControl Ω T rmax (fun t x => r t x + ε j * l t x)) →
        (∀ j, IsStateSolution μ Ω k A K Wbar T (fun t x => r t x + ε j * l t x) (V j)) →
        ∀ t ≤ T, ∀ x ∈ Ω,
          Tendsto (fun j => (V j t x - W t x) / ε j) atTop (𝓝 (ψ t x))

/-- **The necessary conditions for an optimal release ratio.** An optimal ratio admits an
adjoint state with the transversality condition `λ_T = 0`, and at every generation and site it
is the projection onto `[0, r_max]` of `(X - 1) W_t(x) / W̄(x)`, where `X` is a positive root
of the cubic `X³ + b X² + d = 0` with the coefficients built from the adjoint. The root is
unique where `A₁ > 0`, by `strictMonoOn_stationarity`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease
vector management in SIT models: an integrodifference equation approach", *Journal of
Mathematical Biology* 78 (2019), 1821–1839, https://doi.org/10.1007/s00285-019-01327-6,
Theorem 1, equations (11)–(13); the projection at the upper end is the page's reading of the
truncation. -/
theorem_wanted exists_adjoint_of_isOptimalControl {μ : Measure X} {Ω : Set X} {k : X → X → ℝ}
    {A : ℝ} {K Wbar : X → ℝ} {T : ℕ} {rmax : ℝ} {m n s : ℕ → ℝ} {r W : ℕ → X → ℝ}
    (hk : ∀ x y, 0 ≤ k x y) (hkb : ∃ k₁ : ℝ, ∀ x y, k x y ≤ k₁)
    (hWbar : ∀ x ∈ Ω, 0 < Wbar x) (hWpos : ∀ t, ∀ x ∈ Ω, 0 < W t x)
    (hs : ∀ t, 0 < s t) (hrmax : 0 < rmax)
    (hopt : IsOptimalControl μ Ω k A K Wbar T rmax m n s r W) :
    ∃ lam : ℕ → X → ℝ, IsAdjointSolution μ Ω k A K Wbar T m r W lam ∧
      ∀ t < T, ∀ x ∈ Ω, ∃ Xv : ℝ, 0 < Xv ∧
        Xv ^ 3 + cubicCoeffB (coeffB Wbar W t x) (coeffC n Wbar t x) (coeffD s Wbar t x) *
            Xv ^ 2 +
          cubicCoeffD (coeffA μ Ω k A K lam W t x) (coeffB Wbar W t x)
            (coeffD s Wbar t x) = 0 ∧
        r t x = min rmax (max 0 ((Xv - 1) * W t x / Wbar x))

end WantedExt.Biology.Ecology.SterileInsectIntegrodifferenceWanted
