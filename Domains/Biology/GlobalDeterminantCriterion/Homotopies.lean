/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Counting
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# The flow homotopy

For a semiflow on a closed convex set `P ⊆ ℝˢ` with generator `F`, let `r` be the nearest-point
retraction onto `P`. The maps `v ↦ (v - r v) + τ⁻¹ (r v - Φ_τ (r v))` deform
`v ↦ (v - r v) - F (r v)` into maps built from the time-`T` flow. Their zeros are fixed points of
the flow, or equilibria at `τ = 0`. Further deformations end at `v ↦ v - p`.

## References

* J. Hofbauer, "An index theorem for dissipative semiflows", Rocky Mountain Journal of
  Mathematics 20 (1990), 1017–1031, which compares the index of an equilibrium with that of a
  time-`τ` map; the deformation below follows the same idea.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace GlobalDeterminantCriterion

variable {s : ℕ}

/-- A semiflow `Φ` on a closed convex set `P ⊆ ℝˢ` with generator `F`. -/
structure FlowData (s : ℕ) where
  /-- The invariant closed convex set. -/
  P : Set (EuclideanSpace ℝ (Fin s))
  /-- The semiflow. -/
  Φ : ℝ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)
  /-- The generator. -/
  F : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)
  isClosed_P : IsClosed P
  convex_P : Convex ℝ P
  nonempty_P : P.Nonempty
  continuous_F : Continuous F
  continuousOn_Φ : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin s) => Φ q.1 q.2) (Ici 0 ×ˢ P)
  mapsTo_Φ : ∀ t, 0 ≤ t → ∀ v ∈ P, Φ t v ∈ P
  small : ∀ C, IsCompact C → C ⊆ P → ∀ ε > 0, ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀, ∀ q ∈ C,
    ‖Φ τ q - q - τ • F q‖ ≤ ε * τ
  tangent : ∀ q ∈ P, ∀ ν, (∀ w ∈ P, inner ℝ ν (w - q) ≤ 0) → inner ℝ ν (F q) ≤ 0

namespace FlowData

variable (D : FlowData s)

/-- The nearest-point retraction onto `P`. -/
def r (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) := convexProjection D.P v

theorem isComplete_P : IsComplete D.P := D.isClosed_P.isComplete

theorem r_mem (v : EuclideanSpace ℝ (Fin s)) : D.r v ∈ D.P :=
  convexProjection_mem D.nonempty_P D.isComplete_P D.convex_P v

theorem r_variational (v : EuclideanSpace ℝ (Fin s)) :
    ∀ w ∈ D.P, inner ℝ (v - D.r v) (w - D.r v) ≤ 0 :=
  convexProjection_variational D.nonempty_P D.isComplete_P D.convex_P v

theorem r_eq_self {v : EuclideanSpace ℝ (Fin s)} (hv : v ∈ D.P) : D.r v = v :=
  convexProjection_eq_self_of_mem D.nonempty_P D.isComplete_P D.convex_P hv

theorem continuous_r : Continuous D.r :=
  (lipschitzWith_convexProjection D.nonempty_P D.isComplete_P D.convex_P).continuous

/-- If `v - r v` is a nonnegative multiple of `w - r v` for some `w ∈ P`, then `v ∈ P`. -/
theorem eq_r_of_sub_eq_smul {v w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ D.P) {a : ℝ}
    (ha : 0 < a) (h : v - D.r v = a • (w - D.r v)) : v = D.r v := by
  have h1 := D.r_variational v w hw
  have h2 : w - D.r v = a⁻¹ • (v - D.r v) := by
    rw [h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [h2, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h3 : ‖v - D.r v‖ ^ 2 ≤ 0 := by
    rw [← mul_zero a⁻¹] at h1
    exact le_of_mul_le_mul_left h1 (inv_pos.2 ha)
  have : ‖v - D.r v‖ = 0 := by nlinarith [norm_nonneg (v - D.r v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The map `G₀ v = (v - r v) - F (r v)`. -/
def G0 (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) := (v - D.r v) - D.F (D.r v)

/-- **Zeros of `G₀` are the equilibria in `P`.** -/
theorem G0_eq_zero {v : EuclideanSpace ℝ (Fin s)} (h : D.G0 v = 0) : v ∈ D.P ∧ D.F v = 0 := by
  have h1 : v - D.r v = D.F (D.r v) := sub_eq_zero.1 h
  have h2 := D.tangent (D.r v) (D.r_mem v) (v - D.r v) (D.r_variational v)
  rw [h1, real_inner_self_eq_norm_sq] at h2
  have h3 : D.F (D.r v) = 0 := by
    have : ‖D.F (D.r v)‖ = 0 := by nlinarith [norm_nonneg (D.F (D.r v))]
    exact norm_eq_zero.1 this
  have hv : v = D.r v := sub_eq_zero.1 (h1.trans h3)
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [hv]; exact h3

/-- The map `J_τ v = (v - r v) + τ⁻¹ (r v - Φ_τ (r v))`. -/
def Jt (τ : ℝ) (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + τ⁻¹ • (D.r v - D.Φ τ (D.r v))

/-- **Zeros of `J_τ` are fixed points of `Φ_τ`.** -/
theorem Jt_eq_zero {τ : ℝ} (hτ : 0 < τ) {v : EuclideanSpace ℝ (Fin s)} (h : D.Jt τ v = 0) :
    v ∈ D.P ∧ D.Φ τ v = v := by
  have h1 : v - D.r v = τ⁻¹ • (D.Φ τ (D.r v) - D.r v) := by
    rw [← neg_sub (D.r v) (D.Φ τ (D.r v)), smul_neg, eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul (D.mapsTo_Φ τ hτ.le _ (D.r_mem v)) (inv_pos.2 hτ) h1
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hτ.ne')
  exact sub_eq_zero.1 this

/-- The map `J'_λ v = (v - r v) + T⁻¹ (r v - (λ Φ_T (r v) + (1 - λ) p))`. -/
def Jl (T : ℝ) (p : EuclideanSpace ℝ (Fin s)) (l : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + T⁻¹ • (D.r v - (l • D.Φ T (D.r v) + (1 - l) • p))

/-- **Zeros of `J'_λ`.** -/
theorem Jl_eq_zero {T : ℝ} (hT : 0 < T) {p : EuclideanSpace ℝ (Fin s)} (hp : p ∈ D.P) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {v : EuclideanSpace ℝ (Fin s)} (h : D.Jl T p l v = 0) :
    v ∈ D.P ∧ v = l • D.Φ T v + (1 - l) • p := by
  have hw : l • D.Φ T (D.r v) + (1 - l) • p ∈ D.P :=
    D.convex_P (D.mapsTo_Φ T hT.le _ (D.r_mem v)) hp hl0 (by linarith) (by ring)
  have h1 : v - D.r v = T⁻¹ • ((l • D.Φ T (D.r v) + (1 - l) • p) - D.r v) := by
    rw [← neg_sub (D.r v) (l • D.Φ T (D.r v) + (1 - l) • p), smul_neg,
      eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul hw (inv_pos.2 hT) h1
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hT.ne')
  exact (sub_eq_zero.1 this).symm

/-- The map `K_κ v = (v - r v) + κ⁻¹ (r v - p)`. -/
def Kk (p : EuclideanSpace ℝ (Fin s)) (κ : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + κ⁻¹ • (D.r v - p)

/-- **The only zero of `K_κ` is `p`.** -/
theorem Kk_eq_zero {p : EuclideanSpace ℝ (Fin s)} (hp : p ∈ D.P) {κ : ℝ} (hκ : 0 < κ)
    {v : EuclideanSpace ℝ (Fin s)} (h : D.Kk p κ v = 0) : v = p := by
  have h1 : v - D.r v = κ⁻¹ • (p - D.r v) := by
    rw [← neg_sub (D.r v) p, smul_neg, eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul hp (inv_pos.2 hκ) h1
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hκ.ne')
  exact (sub_eq_zero.1 this).symm

end FlowData

end GlobalDeterminantCriterion
