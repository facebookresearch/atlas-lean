/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLawLimit

@[expose] public section

/-! # Revenue curves, weak convergence, and compact parameter sets

* The value laws as probability measures, their weak limits and continuity in a parameter
  (`RevenueCurveLaw.valueLawPM`, `tendsto_valueLawPM`, `continuous_valueLawPM`) are in the public
  module `RevenueCurveLawLimit`.
* `isCompact_inter_feasible`, `exists_isGreatest_feasible`: on a compact parameter set the
  parameters whose expected anonymous-pricing receipt is at most `B` at every price `p > c`
  (constraint (C0) when `c = B = 1`) form a compact set, by the closedness theorem
  `SingleItemPricing.isClosed_setOf_forall_integral_anonymousReceipt_le`, so a nonempty
  feasible part of `[a, b]` has a greatest element. This is the "maximum `Δ_r`" step of the
  Case I.1 reduction of JQ Lemma 7 once the reduction's family is continuous in `Δ`;
  feasibility and the sign of `Δ` are not assumed here.
* `isClosed_setOf_concaveOn`, `isClosed_setOf_forall_nonneg`: concavity on `[0, 1]` and
  nonnegativity of the curves are closed conditions in the parameter.
* `exists_lexMax`: a continuous lexicographic potential attains its maximum on a compact set.

The intercept-raising curve of the reduction is `RevenueCurveLaw.interceptHull` (the infimum of
the affine majorants with intercept at least `c`); the family built from it is `JQCompact.Chop`.
-/

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

/-! ### Compact parameter sets -/

section Compact

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {ν : X → Fin n → ProbabilityMeasure ℝ}

/-- For a finite family of weakly continuous marginal probability laws `x ↦ ν x i`, the
parameters `x` in a compact set `K` whose expected anonymous receipt under the product law
`Measure.pi (fun i => (ν x i : Measure ℝ))` is at most `B` at every real price `p > c` form a
compact set. -/
theorem isCompact_inter_feasible (hν : ∀ i, Continuous fun x => ν x i) {K : Set X}
    (hK : IsCompact K) (c B : ℝ) :
    IsCompact (K ∩ {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (ν x i : Measure ℝ)) ≤ B}) :=
  hK.inter_right (isClosed_setOf_forall_integral_anonymousReceipt_le hν c B)

/-- **A greatest feasible parameter exists in a closed interval.** For a finite family of weakly
continuous marginal probability laws `x ↦ ν x i` parameterized by `ℝ`, if at least one parameter
in `[a, b]` has expected anonymous receipt under the product law at most `B` at every real price
`p > c`, then there is a greatest such feasible parameter in `[a, b]`. -/
theorem exists_isGreatest_feasible {ν : ℝ → Fin n → ProbabilityMeasure ℝ}
    (hν : ∀ i, Continuous fun x => ν x i) {a b : ℝ} (c B : ℝ)
    (hne : (Icc a b ∩ {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (ν x i : Measure ℝ)) ≤ B}).Nonempty) :
    ∃ x, IsGreatest (Icc a b ∩ {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (ν x i : Measure ℝ)) ≤ B}) x :=
  (isCompact_inter_feasible hν isCompact_Icc c B).exists_isGreatest hne

end Compact

/-! ### Structural constraints -/

section Structural

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ → ℝ}

/-- If `x ↦ r x q` is continuous for every `q ∈ [0, 1]`, the set of parameters `x` for which `r
x` is concave on `[0, 1]` is closed. -/
theorem isClosed_setOf_concaveOn (hc : ∀ q ∈ Icc (0 : ℝ) 1, Continuous fun x => r x q) :
    IsClosed {x | ConcaveOn ℝ (Icc 0 1) (r x)} := by
  have e : {x | ConcaveOn ℝ (Icc 0 1) (r x)} =
      ⋂ a ∈ Icc (0 : ℝ) 1, ⋂ b ∈ Icc (0 : ℝ) 1, ⋂ u ∈ Icc (0 : ℝ) 1,
        {x | u * r x a + (1 - u) * r x b ≤ r x (u * a + (1 - u) * b)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h a ha b hb u hu
      have := h.2 ha hb hu.1 (sub_nonneg.2 hu.2) (by ring)
      simpa [smul_eq_mul] using this
    · intro h
      refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv => ?_⟩
      have hv' : v = 1 - u := by linarith
      subst hv'
      simpa [smul_eq_mul] using h a ha b hb u ⟨hu, by linarith⟩
  rw [e]
  refine isClosed_biInter fun a ha => isClosed_biInter fun b hb => isClosed_biInter fun u hu => ?_
  have hmem : u * a + (1 - u) * b ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) ha hb hu.1
    (sub_nonneg.2 hu.2) (by ring) |> fun h => by simpa [smul_eq_mul] using h
  exact isClosed_le (((hc a ha).const_mul u).add ((hc b hb).const_mul (1 - u))) (hc _ hmem)

/-- If `x ↦ r x q` is continuous for every `q ∈ [0, 1]`, the set of parameters `x` for which `r
x` is nonnegative on `[0, 1]` is closed. -/
theorem isClosed_setOf_forall_nonneg (hc : ∀ q ∈ Icc (0 : ℝ) 1, Continuous fun x => r x q) :
    IsClosed {x | ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ r x q} := by
  have e : {x | ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ r x q} = ⋂ q ∈ Icc (0 : ℝ) 1, {x | 0 ≤ r x q} := by
    ext x; simp
  rw [e]
  exact isClosed_biInter fun q hq => isClosed_le continuous_const (hc q hq)

end Structural

/-- Curves continuous on `(0, 1)` (e.g. concave ones) are a.e.-measurable for `quantileLaw`. -/
theorem aemeasurable_of_continuousOn_Ioo {r : ℝ → ℝ} (hr : ContinuousOn r (Ioo 0 1)) :
    AEMeasurable r quantileLaw := by
  rw [quantileLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact hr.aemeasurable measurableSet_Ioo

end MathlibExt.GameTheory.MechanismDesign.JQCompact

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

/-! ### Lexicographic maximization on a compact set -/

/-- A continuous lexicographic potential `(f, g)` attains its maximum on a nonempty compact
set. -/
theorem exists_lexMax {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f g : X → ℝ} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) :
    ∃ x ∈ K, ∀ y ∈ K, f y < f x ∨ (f y = f x ∧ g y ≤ g x) := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hf
  set K₁ := K ∩ f ⁻¹' Ici (f x₀)
  have hK₁c : IsClosed K₁ := hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hK₁ : IsCompact K₁ := hK.of_isClosed_subset hK₁c inter_subset_left
  obtain ⟨x, hx, hgmax⟩ := hK₁.exists_isMaxOn ⟨x₀, hx₀, le_refl (f x₀)⟩ (hg.mono inter_subset_left)
  have hfx : f x = f x₀ := le_antisymm (hmax hx.1) hx.2
  refine ⟨x, hx.1, fun y hy => ?_⟩
  have hy' : f y ≤ f x₀ := hmax hy
  rcases lt_or_eq_of_le hy' with h | h
  · left; rwa [hfx]
  · right
    refine ⟨h.trans hfx.symm, hgmax ⟨hy, ?_⟩⟩
    change f x₀ ≤ f y
    rw [h]

end MathlibExt.GameTheory.MechanismDesign.JQCompact
