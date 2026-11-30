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
private abbrev EndPlane := Module.End ℝ Plane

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
  have hg : orthant.IsReproducing := .of_span_eq_top
    (span_eq_top_of_axes first_state.1 second_state.1)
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

private noncomputable def swap : EndPlane :=
  (innerₗ Plane unit).smulRight unit - LinearMap.id

private noncomputable def reset : EndPlane := (innerₗ Plane unit).smulRight first

private lemma swap_coords (x : Plane) : swap x 0 = x 1 ∧ swap x 1 = x 0 := by
  simp only [swap, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    innerₗ_apply_apply, inner_unit, PiLp.sub_apply, PiLp.smul_apply]
  simp [unit, vec_zero, vec_one]

private lemma swap_first : swap first = second := by
  ext i
  fin_cases i <;> simp [swap_coords, first, second, vec_zero, vec_one]

private lemma reset_state {x : Plane} (hx : x ∈ states) : reset x = first := by
  simp [reset, inner_unit, hx.2]

-- The empty word leaves the first basis state alone. Composition is not commutative here:
-- reset then swap gives the second basis state, but swap then reset gives the first.
example : ([] : List EndPlane).reverse.prod first = first := by simp

example : [reset, swap].reverse.prod first = second ∧ [swap, reset].reverse.prod first = first := by
  simp [mul_apply_eq_comp, reset_state first_state, swap_first, reset_state second_state]

example : second ∈ generatedStateSpace (d := 1) ({first} : Set Plane) {swap} := by
  have h := word_mem_generatedStateSpace (d := 1) (T := {swap}) (w := [swap])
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

private lemma swap_words_state (w : List EndPlane)
    (hw : ∀ A ∈ w, A ∈ ({swap} : Finset EndPlane)) {x : Plane} (hx : x ∈ states) :
    w.reverse.prod x ∈ states := by
  induction w generalizing x with
  | nil => simpa using hx
  | cons A w ih =>
    have hA : A = swap := Finset.mem_singleton.mp (hw A (List.mem_cons_self ..))
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, mul_apply_eq_comp, hA]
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

-- On the normalized state (1-t, t), these complementary effects give t/2 and 1-t/2.
-- The two inequalities describe the nonnegative cone on the two effects.
private def intervalEffectCone : ConvexCone ℝ Plane where
  carrier := {e | 0 ≤ e 0 ∧ e 0 ≤ 2 * e 1}
  smul_mem' r hr e he := by
    change 0 ≤ r * e 0 ∧ r * e 0 ≤ 2 * (r * e 1)
    exact ⟨mul_nonneg hr.le he.1, by nlinarith only [mul_le_mul_of_nonneg_left he.2 hr.le]⟩
  add_mem' e he f hf := by
    change 0 ≤ e 0 + f 0 ∧ e 0 + f 0 ≤ 2 * (e 1 + f 1)
    exact ⟨add_nonneg he.1 hf.1, by linarith [he.2, hf.2]⟩

private noncomputable def halfEffect : Plane := vec 0 (1 / 2)
private def intervalEffects : Set Plane := {e | e ∈ intervalEffectCone ∧ unit - e ∈ intervalEffectCone}

private lemma intervalEffects_iff {e : Plane} :
    e ∈ intervalEffects ↔ e 0 ∈ Icc (0 : ℝ) 1 ∧ 2 * e 1 - e 0 ∈ Icc (0 : ℝ) 1 := by
  change ((0 ≤ e 0 ∧ e 0 ≤ 2 * e 1) ∧
    (0 ≤ (unit - e) 0 ∧ (unit - e) 0 ≤ 2 * (unit - e) 1)) ↔ _
  simp only [PiLp.sub_apply, unit, vec_zero, vec_one, mem_Icc]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
  · exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma half_mem : halfEffect ∈ intervalEffects := by
  rw [intervalEffects_iff]
  norm_num [halfEffect, vec_zero, vec_one]

private lemma complement_half_mem : unit - halfEffect ∈ intervalEffects :=
  ⟨half_mem.2, by simpa only [sub_sub_cancel] using half_mem.1⟩

private lemma span_intervalEffects : Submodule.span ℝ intervalEffects = ⊤ := by
  have hunit : unit ∈ intervalEffects := by
    rw [intervalEffects_iff]
    norm_num [unit, vec_zero, vec_one]
  let L := Submodule.span ℝ intervalEffects
  have hsecond : (2 : ℝ) • halfEffect = second := by
    ext i
    fin_cases i <;> norm_num [PiLp.smul_apply, halfEffect, second, vec_zero, vec_one]
  have h₂ : second ∈ L := hsecond ▸ L.smul_mem 2 (Submodule.subset_span half_mem)
  have h₁ : first ∈ L := axes_complement' ▸ L.sub_mem (Submodule.subset_span hunit) h₂
  apply top_unique
  rw [← span_eq_top_of_axes (s := (L : Set Plane)) h₁ h₂]
  exact Submodule.span_le.mpr Subset.rfl

private lemma intervalGPT : IsSinglePartyGPT (d := 1) unit orthant intervalEffectCone states
    intervalEffects := by
  have hzero : intervalEffectCone.Pointed := by
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2 * 0
    norm_num
  have hclosed : IsClosed (intervalEffectCone : Set Plane) := by
    change IsClosed ({e : Plane | 0 ≤ e 0} ∩ {e : Plane | e 0 ≤ 2 * e 1})
    exact (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_le (EuclideanSpace.proj 0).continuous
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))
  have hsalient : intervalEffectCone.Salient := by
    intro e he he0 hne
    have h : 0 ≤ e 0 ∧ e 0 ≤ 2 * e 1 := he
    have h' : 0 ≤ -e 0 ∧ -e 0 ≤ 2 * -e 1 := hne
    apply he0
    ext i
    change e i = 0
    have hg : ∀ j : Fin 2, e j = 0 := Fin.forall_fin_two.mpr
      ⟨by linarith [h.1, h'.1], by linarith [h.1, h.2, h'.1, h'.2]⟩
    exact hg i
  have hgen : intervalEffectCone.IsReproducing := .of_span_eq_top <| by
    apply top_unique
    rw [← span_intervalEffects]
    exact Submodule.span_mono fun e he => he.1
  have hint : unit ∈ interior (intervalEffectCone : Set Plane) := by
    refine mem_interior.mpr ⟨{e : Plane | 0 < e 0} ∩ {e : Plane | e 0 < 2 * e 1},
      fun e he => ⟨he.1.le, he.2.le⟩, ?_, ?_⟩
    · exact (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isOpen_lt (EuclideanSpace.proj 0).continuous
          (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    · change 0 < unit 0 ∧ unit 0 < 2 * unit 1
      norm_num [unit, vec_zero, vec_one]
  have hg : orthant.IsReproducing := .of_span_eq_top
    (span_eq_top_of_axes first_state.1 second_state.1)
  have hstates : states = {x | x ∈ orthant ∧ ⟪unit, x⟫ = 1} := by simp [states, inner_unit]
  rw [hstates, intervalEffects]
  refine isSinglePartyGPT_of_cones orthant_zero orthant_closed orthant_salient hg hzero hclosed
    hsalient hgen ?_ hint ?_ span_intervalEffects
  · intro e he x hx
    have he' : 0 ≤ e 0 ∧ e 0 ≤ 2 * e 1 := he
    rw [inner_plane]
    exact add_nonneg (mul_nonneg he'.1 (hx 0)) (mul_nonneg (by linarith [he'.1, he'.2]) (hx 1))
  · rw [← hstates]
    exact state_affine_dimension

-- An arbitrary physical effect has probability in [0,1] throughout the enlarged interval.
private lemma interval_pairing {e x : Plane} (he : e ∈ intervalEffects) (hx : x 0 + x 1 = 1)
    (ht : x 1 ∈ Icc (0 : ℝ) 2) : ⟪e, x⟫ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hb⟩ := intervalEffects_iff.mp he
  have h₀ : x 0 = 1 - x 1 := by linarith
  have h : ⟪e, x⟫ = (1 - x 1 / 2) * e 0 + (x 1 / 2) * (2 * e 1 - e 0) := by
    rw [inner_plane, h₀]
    ring
  rw [h]
  have hr : 0 ≤ 1 - x 1 / 2 := by linarith [ht.2]
  have hs : 0 ≤ x 1 / 2 := by linarith [ht.1]
  refine ⟨add_nonneg (mul_nonneg hr ha.1) (mul_nonneg hs hb.1), ?_⟩
  calc
    _ ≤ (1 - x 1 / 2) * 1 + (x 1 / 2) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left ha.2 hr) (mul_le_mul_of_nonneg_left hb.2 hs)
    _ = 1 := by ring

private noncomputable def shift : EndPlane :=
  LinearMap.id + (innerₗ Plane unit).smulRight (vec (-1) 1)

private lemma shift_coords (x : Plane) :
    shift x 0 = x 0 - (x 0 + x 1) ∧ shift x 1 = x 1 + (x 0 + x 1) := by
  simp [shift, inner_unit, PiLp.add_apply, PiLp.smul_apply, vec_zero, vec_one, sub_eq_add_neg]

private lemma shift_norm (x : Plane) : ⟪unit, shift x⟫ = ⟪unit, x⟫ := by
  simp only [inner_unit, (shift_coords x).1, (shift_coords x).2]
  ring

-- All one-letter pairings are safe, independently of the consistency criterion.
example (e x : Plane) (he : e ∈ intervalEffects) (hx : x ∈ states) :
    ⟪e, shift x⟫ ∈ Icc (0 : ℝ) 1 := by
  apply interval_pairing he
  · rw [← inner_unit, shift_norm, inner_unit]
    exact hx.2
  · rw [(shift_coords x).2, hx.2]
    exact ⟨by linarith [hx.1 1], by linarith [hx.1 0, hx.2]⟩

-- Starting at t=1, after two shifts t=3 and the complement has probability 1-3/2 = -1/2.
private lemma two_shifts_pairing :
    ⟪unit - halfEffect, [shift, shift].reverse.prod second⟫ = -(1 / 2) := by
  simp [mul_apply_eq_comp, inner_plane, (shift_coords _).1, (shift_coords _).2,
    PiLp.sub_apply, unit, halfEffect, second, vec_zero, vec_one]
  norm_num

example : ¬IsConsistentGPTTransformations (d := 1) unit orthant intervalEffectCone states
    intervalEffects {shift} := by
  intro hc
  have hp := (isConsistentGPTTransformations_iff.mp hc).2.2 _ complement_half_mem _ second_state
    [shift, shift] (by simp)
  rw [two_shifts_pairing] at hp
  norm_num at hp

private noncomputable def resetTwo : EndPlane := (innerₗ Plane unit).smulRight (vec (-1) 2)

private lemma resetTwo_eval {x : Plane} (hx : x 0 + x 1 = 1) : resetTwo x = vec (-1) 2 := by
  simp [resetTwo, inner_unit, hx]

private lemma resetTwo_norm (x : Plane) : ⟪unit, resetTwo x⟫ = ⟪unit, x⟫ := by
  simp [resetTwo, inner_unit, PiLp.smul_apply, vec_zero, vec_one]
  ring

private lemma reset_words_bounds (w : List EndPlane) (hw : ∀ A ∈ w, A ∈ ({resetTwo} : Finset _))
    {x : Plane} (hn : x 0 + x 1 = 1) (ht : x 1 ∈ Icc (0 : ℝ) 2) :
    (w.reverse.prod x) 0 + (w.reverse.prod x) 1 = 1 ∧ (w.reverse.prod x) 1 ∈ Icc (0 : ℝ) 2 := by
  induction w generalizing x with
  | nil => simpa using And.intro hn ht
  | cons A w ih =>
    have hA := Finset.mem_singleton.mp (hw A (List.mem_cons_self ..))
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, mul_apply_eq_comp, hA,
      resetTwo_eval hn]
    apply ih (fun B hB => hw B (List.mem_cons_of_mem _ hB)) <;> norm_num [vec_zero, vec_one]

-- Resetting to t=2 leaves the starting state space, but all words remain physically valid.
example : resetTwo first ∉ states := by
  rw [resetTwo_eval first_state.2]
  intro hx
  have h : 0 ≤ vec (-1) 2 0 := hx.1 0
  norm_num [vec_zero] at h

example : IsConsistentGPTTransformations (d := 1) unit orthant intervalEffectCone states
    intervalEffects {resetTwo} := by
  apply isConsistentGPTTransformations_iff.mpr
  refine ⟨intervalGPT, fun A hA x => ?_, fun e he x hx w hw => ?_⟩
  · rw [Finset.mem_singleton.mp hA]
    exact resetTwo_norm x
  · have hb := reset_words_bounds w hw hx.2 ⟨hx.1 1, by linarith [hx.1 0, hx.2]⟩
    exact (interval_pairing he hb.1 hb.2).1

-- Zero would give nonnegative pairings, but it does not preserve the unit pairing.
example : ¬IsConsistentGPTTransformations (d := 1) unit orthant orthant states effects {0} := by
  intro h
  have hnorm := (isConsistentGPTTransformations_iff.mp h).2.1 0 (by simp) first
  simp [inner_unit, first, vec_zero, vec_one] at hnorm

end MathlibExt.QuantumInformation.Foundations
