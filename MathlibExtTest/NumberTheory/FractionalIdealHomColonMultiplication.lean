/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FractionalIdealHomColonMultiplication
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open scoped nonZeroDivisors

example {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (J : FractionalIdeal R⁰ K) (h : J ≠ 0) : Nonempty ((J / J) ≃ₗ[R] (J →ₗ[R] J)) := by
  obtain ⟨e, _⟩ := fractional_ideal_hom_colon_multiplication R K J J h h
  exact ⟨e⟩

-- The equivalence multiplies: with `J = 4ℤ` and `I = 6ℤ`, the multiplier `3/2` sends `4` to `6`.
example :
    let J := FractionalIdeal.spanSingleton ℤ⁰ (4 : ℚ)
    let I := FractionalIdeal.spanSingleton ℤ⁰ (6 : ℚ)
    ∃ hJ : J ≠ 0, ∃ x : I / J, ∃ y : J, (x : ℚ) = 3 / 2 ∧ (y : ℚ) = 4 ∧
      (colonMulEquiv ℤ ℚ I J hJ x y : ℚ) = 6 := by
  intro J I
  have hJ : J ≠ 0 := by simp [J]
  have hx : (3 / 2 : ℚ) ∈ I / J := by
    rw [FractionalIdeal.spanSingleton_div_spanSingleton]
    convert FractionalIdeal.mem_spanSingleton_self ℤ⁰ ((6 : ℚ) / 4) using 1; norm_num
  refine ⟨hJ, ⟨_, hx⟩, ⟨4, FractionalIdeal.mem_spanSingleton_self ℤ⁰ _⟩, rfl, rfl, ?_⟩
  rw [colonMulEquiv_apply]; norm_num

-- With the zero target every multiplier is zero, and so is every map into it.
example (J : FractionalIdeal ℤ⁰ ℚ) (hJ : J ≠ 0) (x : (0 : FractionalIdeal ℤ⁰ ℚ) / J) :
    (x : ℚ) = 0 := by
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff (J : Submodule ℤ ℚ)).mp (by
    intro e; exact hJ (FractionalIdeal.coeToSubmodule_eq_bot.mp e))
  have h := (colonMulEquiv ℤ ℚ 0 J hJ x ⟨d, hd⟩).property
  have h0 := (FractionalIdeal.mem_zero_iff (S := ℤ⁰)).mp h
  rw [colonMulEquiv_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_right hd0
