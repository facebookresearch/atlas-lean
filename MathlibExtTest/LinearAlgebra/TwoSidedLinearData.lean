/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TwoSidedLinearData
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open LinearMap Submodule Module TwoSidedLinearData

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.11 (Proposition 8.1.19), p. 19.
-- The space of linear maps between finite-dimensional real spaces is itself finite dimensional.
-- https://www.jirka.org/ra/
example {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] : FiniteDimensional ℝ (V →ₗ[ℝ] W) ∧
    finrank ℝ (V →ₗ[ℝ] W) = finrank ℝ V * finrank ℝ W :=
  ⟨inferInstance, Module.finrank_linearMap ..⟩

private abbrev Plane := ℚ × ℚ
private abbrev column := inl ℚ ℚ ℚ
private abbrev row := LinearMap.fst ℚ ℚ ℚ
private abbrev second := LinearMap.snd ℚ ℚ ℚ
private abbrev scalarId : ℚ →ₗ[ℚ] ℚ := LinearMap.id

-- The first column (2,3) and the first row (2,5) agree at their common entry. Replacing the
-- latter by (7,5) violates just that compatibility condition.
example : let B := ((2 : ℚ) • scalarId).prod ((3 : ℚ) • scalarId)
    let D := (2 : ℚ) • row + (5 : ℚ) • second
    let D' := (7 : ℚ) • row + (5 : ℚ) • second
    (∃ X : Plane →ₗ[ℚ] Plane, X ∘ₗ column = B ∧ row ∘ₗ X = D) ∧
      ¬ (∃ X : Plane →ₗ[ℚ] Plane, X ∘ₗ column = B ∧ row ∘ₗ X = D') := by
  intro B D D'; constructor
  · apply (solvable_iff ..).mpr
    refine ⟨?_, ?_, LinearMap.ext fun t => ?_⟩
    · rw [ker_eq_bot.mpr inl_injective]; exact bot_le
    · rw [range_eq_top.mpr fst_surjective]; exact le_top
    · simp [B, D, column, row, second, scalarId]
  · intro h; have hc := ((solvable_iff ..).mp h).2.2
    have he := LinearMap.congr_fun hc 1; norm_num [B, D', column, row, second, scalarId] at he

-- The square alone is insufficient in two more ways. With A=C=0 the square commutes
-- regardless of the data, but an identity map prescribed on either side is impossible.
example : let O : ℚ →ₗ[ℚ] ℚ := 0
    O ∘ₗ scalarId = O ∘ₗ O ∧ O ∘ₗ O = scalarId ∘ₗ O ∧
    ¬ (∃ X : ℚ →ₗ[ℚ] ℚ, X ∘ₗ O = scalarId ∧ O ∘ₗ X = O) ∧
    ¬ (∃ X : ℚ →ₗ[ℚ] ℚ, X ∘ₗ O = O ∧ O ∘ₗ X = scalarId) := by
  intro O; refine ⟨by simp [O], by simp [O], ?_, ?_⟩
  · intro h; have hk := ((solvable_iff ..).mp h).1
    have he := hk (show (1 : ℚ) ∈ ker O by simp [O]); norm_num [mem_ker, scalarId] at he
  · intro h; have hr := ((solvable_iff ..).mp h).2.1
    have he := hr (mem_range_self scalarId 1); simp [O, scalarId] at he

-- The lower-right entry is not observed. Changing it from 0 to 9 produces the unique
-- quotient-to-kernel parameter, and conversely any such parameter preserves the first row.
example : let Δ := (inr ℚ ℚ ℚ) ∘ₗ ((9 : ℚ) • second)
    ∃! L : (Plane ⧸ range column) →ₗ[ℚ] ker row, ∀ v, Δ v = (L (column.range.mkQ v) : Plane) := by
  intro Δ; have he := (fiber_iff column row 0 Δ).mp (by
    constructor <;> apply LinearMap.ext <;> intro x <;> simp [Δ, column, row, second])
  simpa only [LinearMap.zero_apply, sub_zero] using he

example (X : Plane →ₗ[ℚ] Plane)
    (h : ∃! L : (Plane ⧸ range column) →ₗ[ℚ] ker row, ∀ v, X v = (L (column.range.mkQ v) : Plane)) :
    (X (0, 1)).1 = 0 := by
  have he := (fiber_iff column row 0 X).mpr (by simpa only [LinearMap.zero_apply, sub_zero] using h)
  exact LinearMap.congr_fun he.2 (0, 1)

example : finrank ℚ (ker ((lcomp ℚ Plane column).prod (llcomp ℚ Plane Plane ℚ row))) = 1 := by
  rw [invisible_dimension, finrank_range_of_inj (f := column) inl_injective,
    range_eq_top.mpr (fst_surjective (R := ℚ) (M := ℚ) (M₂ := ℚ))]
  simp [Plane, finrank_prod]

-- Over the integers the three data conditions alone are not sufficient: the extension would
-- take 2 to 1, even though every integer-linear endomorphism takes 2 to an even number.
example : let A := (2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    let I : ℤ →ₗ[ℤ] ℤ := LinearMap.id
    let O : ℤ →ₗ[ℤ] ℤ := 0
    (ker A ≤ ker I ∧ range O ≤ range O ∧ O ∘ₗ I = O ∘ₗ A) ∧
      ¬ ∃ X : ℤ →ₗ[ℤ] ℤ, X ∘ₗ A = I ∧ O ∘ₗ X = O := by
  intro A I O; refine ⟨⟨?_, le_rfl, by simp [O]⟩, ?_⟩
  · intro x hx; change 2 * x = 0 at hx; change x = 0; omega
  · rintro ⟨X, h, _⟩
    have he := LinearMap.congr_fun h 1
    change X ((2 : ℤ) • (1 : ℤ)) = 1 at he
    rw [map_smul] at he; change 2 * X 1 = 1 at he; omega
