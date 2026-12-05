/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import MathlibExt.Analysis.Meromorphic.RiemannSphere

@[expose] public section

open Set Filter Polynomial
open scoped Topology

namespace MathlibExtTest.Analysis.Meromorphic.RiemannSphere

/-! Orders of polynomials and rational functions. -/

/-- `X ^ 2 - 1` has order `1` at `1`. -/
example : meromorphicOrderAt (fun w : ℂ ↦ (X ^ 2 - 1 : ℂ[X]).eval w) 1 = (1 : ℤ) := by
  have h : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hne : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
    rw [h]
    exact mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))
  rw [meromorphicOrderAt_eval hne, h, rootMultiplicity_mul (by rw [← h]; exact hne),
    rootMultiplicity_X_sub_C_self, rootMultiplicity_X_sub_C]
  norm_num

/-- `z ↦ z ^ 3` has order `-3` at `∞`. -/
example : meromorphicOrderAt (fun w : ℂ ↦ (X ^ 3 : ℂ[X]).eval w⁻¹) 0 = (-3 : ℤ) := by
  rw [meromorphicOrderAt_eval_comp_inv (pow_ne_zero 3 X_ne_zero), natDegree_X_pow]
  rfl

/-- `z ↦ 1 / z ^ 2` has order `-2` at `0` and `2` at `∞`. -/
example : meromorphicOrderAt (fun w : ℂ ↦ (1 : ℂ[X]).eval w / (X ^ 2 : ℂ[X]).eval w) 0 =
    (-2 : ℤ) ∧
    meromorphicOrderAt (fun w : ℂ ↦ (1 : ℂ[X]).eval w⁻¹ / (X ^ 2 : ℂ[X]).eval w⁻¹) 0 =
      (2 : ℤ) := by
  constructor
  · have hX : (X ^ 2 : ℂ[X]) = (X - C 0) ^ 2 := by simp
    rw [meromorphicOrderAt_eval_div one_ne_zero (pow_ne_zero 2 X_ne_zero), hX,
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (by simp)]
    rfl
  · rw [meromorphicOrderAt_eval_div_comp_inv one_ne_zero (pow_ne_zero 2 X_ne_zero)]
    simp

/-! Root multiplicities add up to the degree. -/

example : ∑ z ∈ ({0, 1} : Finset ℂ), (((X ^ 2 * (X - C 1)) : ℂ[X]).rootMultiplicity z : ℤ) =
    3 := by
  classical
  have hne : (X ^ 2 * (X - C 1) : ℂ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1)
  rw [sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits _)]
  · rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1), natDegree_X_pow,
      natDegree_X_sub_C]
    rfl
  · intro z hz
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_mul, eval_pow, eval_X, eval_sub,
      eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> simp

/-! The main theorems, for `z ↦ z⁻¹`, which is meromorphic on the Riemann sphere. -/

/-- `z ↦ z⁻¹` is meromorphic on `ℂ`. -/
theorem meromorphicOn_inv : MeromorphicOn (fun z : ℂ ↦ z⁻¹) univ :=
  fun z _ ↦ (MeromorphicAt.id z).inv

/-- `z ↦ z⁻¹` is meromorphic at `∞`. -/
theorem meromorphicAt_inv_inv : MeromorphicAt (fun w : ℂ ↦ (w⁻¹)⁻¹) 0 := by
  refine (MeromorphicAt.id (0 : ℂ)).congr ?_
  filter_upwards with w
  simp

example : ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ z, (fun z : ℂ ↦ z⁻¹) =ᶠ[𝓝[≠] z]
    fun w ↦ p.eval w / q.eval w) ∧
      (fun w : ℂ ↦ (w⁻¹)⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ :=
  meromorphicOn_inv.exists_polynomial_eventuallyEq_div meromorphicAt_inv_inv

/-- For `z ↦ z⁻¹`, which is not locally zero, the numerator can be taken nonzero. -/
example : ∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧ (∀ z, (fun z : ℂ ↦ z⁻¹) =ᶠ[𝓝[≠] z]
    fun w ↦ p.eval w / q.eval w) ∧
      (fun w : ℂ ↦ (w⁻¹)⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ := by
  refine meromorphicOn_inv.exists_polynomial_eventuallyEq_div_of_ne_top meromorphicAt_inv_inv
    ⟨1, ?_⟩
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (analyticAt_inv (𝕜 := ℂ) one_ne_zero).meromorphicAt).mpr ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds one_ne_zero)] with w hw
  exact inv_ne_zero hw

/-- The codiscrete form, for `z ↦ z⁻¹`. -/
example : ∃ p q : ℂ[X], q ≠ 0 ∧ (fun z : ℂ ↦ z⁻¹) =ᶠ[codiscrete ℂ]
    (fun w ↦ p.eval w / q.eval w) ∧
      (fun w : ℂ ↦ (w⁻¹)⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ :=
  meromorphicOn_inv.exists_polynomial_eventuallyEq_codiscrete_div meromorphicAt_inv_inv

/-- The locally zero case: the zero function is the rational function `0 / 1`. -/
example : ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ z, (0 : ℂ → ℂ) =ᶠ[𝓝[≠] z] fun w ↦ p.eval w / q.eval w) ∧
    (fun w : ℂ ↦ (0 : ℂ → ℂ) w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ :=
  MeromorphicOn.exists_polynomial_eventuallyEq_div (fun z _ ↦ MeromorphicAt.const 0 z)
    (MeromorphicAt.const 0 0)

/-- The orders of `z ↦ z⁻¹` (`-1` at `0`, `1` at `∞`) add up to `0`. -/
example : {z : ℂ | meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) z ≠ 0}.Finite ∧
    ∑ᶠ z, (meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) z).untop₀ +
      (meromorphicOrderAt (fun w : ℂ ↦ (w⁻¹)⁻¹) 0).untop₀ = 0 := by
  refine meromorphicOn_inv.finsum_meromorphicOrderAt_add_meromorphicOrderAt_comp_inv_eq_zero
    meromorphicAt_inv_inv ⟨1, ?_⟩
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (analyticAt_inv (𝕜 := ℂ) one_ne_zero).meromorphicAt).mpr ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds one_ne_zero)] with w hw
  exact inv_ne_zero hw

/-- A rational function satisfies the hypotheses: the converse direction of the characterization.
-/
example (p q : ℂ[X]) (hq : q ≠ 0) :
    MeromorphicOn (fun w ↦ p.eval w / q.eval w) univ ∧
      MeromorphicAt (fun w ↦ p.eval w⁻¹ / q.eval w⁻¹) 0 :=
  meromorphicOn_univ_and_meromorphicAt_comp_inv_iff.mpr
    ⟨p, q, hq, fun _ ↦ EventuallyEq.rfl, EventuallyEq.rfl⟩

end MathlibExtTest.Analysis.Meromorphic.RiemannSphere
