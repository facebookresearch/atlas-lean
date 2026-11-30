/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Foundations.SinglePartyGPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathlibExt.QuantumInformation.Foundations

open Set
open scoped RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def vec (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

private def first : Plane := vec 1 0
private def second : Plane := vec 0 1
private def unit : Plane := vec 1 1

private lemma vec_zero (a b : ℝ) : vec a b 0 = a := rfl
private lemma vec_one (a b : ℝ) : vec a b 1 = b := rfl

private lemma inner_plane (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_unit (x : Plane) : ⟪unit, x⟫ = x 0 + x 1 := by
  simp [inner_plane, unit, vec_zero, vec_one]

private def orthant : ConvexCone ℝ Plane where
  carrier := {x | ∀ i, 0 ≤ x i}
  smul_mem' _ hr _ hx i := mul_nonneg hr.le (hx i)
  add_mem' _ hx _ hy i := add_nonneg (hx i) (hy i)

private lemma orthant_closed : IsClosed (orthant : Set Plane) := by
  have h : (orthant : Set Plane) = ⋂ i : Fin 2, {x : Plane | 0 ≤ x i} := by
    ext x
    rw [mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun i => isClosed_le continuous_const (EuclideanSpace.proj i).continuous

private lemma orthant_zero : orthant.Pointed := by
  change ∀ i : Fin 2, (0 : ℝ) ≤ 0
  simp

private lemma orthant_salient : orthant.Salient := by
  intro x hx hx0 hy
  apply hx0
  ext i
  have h₁ : 0 ≤ x i := hx i
  have h₂ : 0 ≤ -x i := hy i
  change x i = 0
  linarith

private lemma unit_interior : unit ∈ interior (orthant : Set Plane) := by
  refine mem_interior.mpr ⟨⋂ i : Fin 2, {x : Plane | 0 < x i}, ?_, ?_, ?_⟩
  · intro x hx i
    exact ((mem_iInter.mp hx i) : 0 < x i).le
  · exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (EuclideanSpace.proj i).continuous
  · apply mem_iInter.mpr
    exact Fin.forall_fin_two.mpr (by norm_num [unit, vec_zero, vec_one])

private lemma span_eq_top_of_axes {s : Set Plane} (h₀ : first ∈ s) (h₁ : second ∈ s) :
    Submodule.span ℝ s = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
  apply Submodule.span_mono
  have hfirst : EuclideanSpace.basisFun (Fin 2) ℝ 0 = first := by
    rw [EuclideanSpace.basisFun_apply]
    ext j
    fin_cases j <;> simp [first, vec_zero, vec_one]
  have hsecond : EuclideanSpace.basisFun (Fin 2) ℝ 1 = second := by
    rw [EuclideanSpace.basisFun_apply]
    ext j
    fin_cases j <;> simp [second, vec_zero, vec_one]
  rintro x ⟨i, rfl⟩
  have h : ∀ j : Fin 2, EuclideanSpace.basisFun (Fin 2) ℝ j ∈ s :=
    Fin.forall_fin_two.mpr ⟨hfirst.symm ▸ h₀, hsecond.symm ▸ h₁⟩
  exact h i

private def states : Set Plane := {x | x ∈ orthant ∧ x 0 + x 1 = 1}
private def effects : Set Plane := {x | x ∈ orthant ∧ unit - x ∈ orthant}

private lemma first_state : first ∈ states := by
  refine ⟨Fin.forall_fin_two.mpr ?_, by norm_num [first, vec_zero, vec_one]⟩
  norm_num [first, vec_zero, vec_one]

private lemma second_state : second ∈ states := by
  refine ⟨Fin.forall_fin_two.mpr ?_, by norm_num [second, vec_zero, vec_one]⟩
  norm_num [second, vec_zero, vec_one]

private lemma axes_complement : unit - first = second := by
  ext i
  fin_cases i <;> norm_num [PiLp.sub_apply, unit, first, second, vec_zero, vec_one]

private lemma axes_complement' : unit - second = first := by
  rw [← axes_complement, sub_sub_cancel]

private lemma first_effect : first ∈ effects :=
  ⟨first_state.1, axes_complement ▸ second_state.1⟩

private lemma second_effect : second ∈ effects :=
  ⟨second_state.1, axes_complement' ▸ first_state.1⟩

private lemma pairing_nonneg (e x : Plane) (he : e ∈ orthant) (hx : x ∈ orthant) :
    0 ≤ ⟪e, x⟫ := by
  rw [inner_plane]
  exact add_nonneg (mul_nonneg (he 0) (hx 0)) (mul_nonneg (he 1) (hx 1))

private lemma state_affine_dimension : Module.finrank ℝ (affineSpan ℝ states).direction = 1 := by
  have hpair : ({first, second} : Set Plane) ⊆ states := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨first_state, second_state⟩
  have heq : affineSpan ℝ states = affineSpan ℝ ({first, second} : Set Plane) := by
    refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_mono ℝ hpair)
    intro x hx
    have h : x = x 0 • (first - second) + second := by
      ext i
      have hn : x 0 + x 1 = 1 := hx.2
      fin_cases i <;>
        simp [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, first, second, vec_zero, vec_one]
      linarith
    rw [h]
    exact smul_vsub_rev_vadd_mem_affineSpan_pair (k := ℝ) (x 0) first second
  have hne : first - second ≠ 0 := by
    intro h
    have h' := congrArg (fun x : Plane => x 0) h
    norm_num [PiLp.sub_apply, PiLp.zero_apply, first, second, vec_zero, vec_one] at h'
  rw [heq, direction_affineSpan, vectorSpan_pair, vsub_eq_sub, finrank_span_singleton hne]

private lemma bitGPT : IsSinglePartyGPT (d := 1) unit orthant orthant states effects := by
  have hg := span_eq_top_of_axes first_state.1 second_state.1
  have hstates : states = {x | x ∈ orthant ∧ ⟪unit, x⟫ = 1} := by simp [states, inner_unit]
  rw [hstates, effects]
  refine isSinglePartyGPT_of_cones orthant_zero orthant_closed orthant_salient hg
    orthant_zero orthant_closed orthant_salient hg (fun e he x hx => pairing_nonneg e x he hx)
    unit_interior ?_ (span_eq_top_of_axes first_effect second_effect)
  rw [← hstates]
  exact state_affine_dimension

-- The two actual probabilities at (1/4, 3/4) are computed without the GPT API.
example : ⟪first, vec (1 / 4) (3 / 4)⟫ = 1 / 4 ∧
    ⟪unit - first, vec (1 / 4) (3 / 4)⟫ = 3 / 4 := by
  rw [axes_complement]
  norm_num [inner_plane, first, second, vec_zero, vec_one]

example : ⟪first, second⟫ ∈ Icc (0 : ℝ) 1 :=
  bitGPT.probability_mem_Icc first_effect second_state

private noncomputable def swap : Plane →ₗ[ℝ] Plane :=
  (innerₗ Plane unit).smulRight unit - LinearMap.id

private noncomputable def reset : Plane →ₗ[ℝ] Plane := (innerₗ Plane unit).smulRight first

private noncomputable def bad : Plane →ₗ[ℝ] Plane := (innerₗ Plane unit).smulRight (vec 2 (-1))

private lemma swap_coords (x : Plane) : swap x 0 = x 1 ∧ swap x 1 = x 0 := by
  simp only [swap, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    innerₗ_apply_apply, inner_unit, PiLp.sub_apply, PiLp.smul_apply]
  simp [unit, vec_zero, vec_one]

private lemma swap_first : swap first = second := by
  ext i
  fin_cases i <;> simp [swap_coords, first, second, vec_zero, vec_one]

private lemma reset_state {x : Plane} (hx : x ∈ states) : reset x = first := by
  simp [reset, inner_unit, hx.2]

private lemma bad_norm (x : Plane) : ⟪unit, bad x⟫ = ⟪unit, x⟫ := by
  simp [bad, inner_unit, PiLp.smul_apply, vec_zero, vec_one]
  ring

-- The empty word leaves the first basis state alone. Composition is not commutative here:
-- reset then swap gives the second basis state, but swap then reset gives the first.
example : transformationProduct (d := 1) [] first = first := by simp

example : transformationProduct (d := 1) [reset, swap] first = second ∧
    transformationProduct (d := 1) [swap, reset] first = first := by
  simp [reset_state first_state, swap_first, reset_state second_state]

example : second ∈ generatedStateSpace (d := 1) ({first} : Set Plane) {swap} := by
  have h := transformationProduct_mem_generatedStateSpace (d := 1) (T := {swap}) (w := [swap])
    (by simp) (mem_singleton first)
  simpa [swap_first] using h

-- For no generators the only orbit point of a singleton is its initial state.
example : generatedStateSpace (d := 1) ({first} : Set Plane) ∅ = {first} := by
  rw [generatedStateSpace_empty]
  exact subset_antisymm (closedConvexHull_min Subset.rfl (convex_singleton first) isClosed_singleton)
    subset_closedConvexHull

-- The generated hull includes a nontrivial convex mixture even without any generators.
example : (1 / 2 : ℝ) • first + (1 / 2 : ℝ) • second ∈
    generatedStateSpace (d := 1) ({first, second} : Set Plane) ∅ := by
  rw [generatedStateSpace_empty]
  apply convex_closedConvexHull (subset_closedConvexHull (mem_insert _ _))
    (subset_closedConvexHull (mem_insert_of_mem _ (mem_singleton _))) <;> norm_num

-- The start of this open ray is a limit, not an orbit point.
example : first ∈ generatedStateSpace (d := 1)
    ((fun t : ℝ => first + t • second) '' Ioi 0) ∅ := by
  rw [generatedStateSpace_empty]
  apply closure_subset_closedConvexHull
  have hc : Continuous (fun t : ℝ => first + t • second) := by fun_prop
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
  simpa using mem_closure_image (f := fun t : ℝ => first + t • second) hc.continuousAt h0

private lemma swap_state {x : Plane} (hx : x ∈ states) : swap x ∈ states := by
  refine ⟨Fin.forall_fin_two.mpr ?_, ?_⟩
  · rw [(swap_coords x).1, (swap_coords x).2]
    exact ⟨hx.1 1, hx.1 0⟩
  · change swap x 0 + swap x 1 = 1
    rw [(swap_coords x).1, (swap_coords x).2, add_comm]
    exact hx.2

private lemma swap_words_state (w : List (Plane →ₗ[ℝ] Plane))
    (hw : ∀ A ∈ w, A ∈ ({swap} : Finset (Plane →ₗ[ℝ] Plane))) {x : Plane} (hx : x ∈ states) :
    transformationProduct (d := 1) w x ∈ states := by
  induction w generalizing x with
  | nil => simpa using hx
  | cons A w ih =>
    have hA : A = swap := Finset.mem_singleton.mp (hw A (List.mem_cons_self ..))
    rw [transformationProduct_cons_apply, hA]
    exact ih (fun B hB => hw B (List.mem_cons_of_mem _ hB)) (swap_state hx)

private lemma swap_consistent :
    IsConsistentGPTTransformations (d := 1) unit orthant orthant states effects {swap} := by
  apply isConsistentGPTTransformations_iff.mpr
  refine ⟨bitGPT, ?_, fun e he x hx w hw => pairing_nonneg e _ he.1 (swap_words_state w hw hx).1⟩
  intro A hA x
  rw [Finset.mem_singleton.mp hA, inner_unit, inner_unit, (swap_coords x).1, (swap_coords x).2,
    add_comm]

example : HasConsistentGPTRealization (d := 1) unit {swap} :=
  swap_consistent.hasConsistentGPTRealization

-- The map x ↦ (x₀ + x₁)(2, -1) preserves normalization, but gives the second effect probability
-- -1 at the initial state (1, 0). The calculation is separate from the consistency criterion.
private lemma bad_pairing : ⟪second, transformationProduct (d := 1) [bad] first⟫ = -1 := by
  have h : bad first = vec 2 (-1) := by
    simp only [bad, LinearMap.smulRight_apply, innerₗ_apply_apply, inner_unit]
    simp [first, vec_zero, vec_one]
  simp [h, inner_plane, second, vec_zero, vec_one]

example : ∀ x, ⟪unit, bad x⟫ = ⟪unit, x⟫ := bad_norm

example : ¬IsConsistentGPTTransformations (d := 1) unit orthant orthant states effects {bad} := by
  intro h
  have hp := (isConsistentGPTTransformations_iff.mp h).2.2 second second_effect first first_state
    [bad] (by simp)
  linarith [bad_pairing]

-- Zero would give nonnegative pairings, but it does not preserve the unit pairing.
example : ¬IsConsistentGPTTransformations (d := 1) unit orthant orthant states effects {0} := by
  intro h
  have hnorm := (isConsistentGPTTransformations_iff.mp h).2.1 0 (by simp) first
  simp [inner_unit, first, vec_zero, vec_one] at hnorm

end MathlibExt.QuantumInformation.Foundations
