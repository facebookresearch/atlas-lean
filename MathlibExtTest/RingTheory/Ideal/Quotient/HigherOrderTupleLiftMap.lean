/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Prod

/-! # Projecting higher-word directions and shifted lifts -/

open Ideal.Quotient
open scoped BigOperators

namespace HigherOrderTupleLiftMapTest

private abbrev R := ZMod 27
private def J : Ideal R := Ideal.span {9}
private abbrev I : Ideal (R × R) := J.prod J
private abbrev f : R × R →+* R := RingHom.fst R R
private theorem hf : I ≤ J.comap f := fun _ h ↦ h.1

private theorem nine_mem : (9 : R) ∈ J := Ideal.subset_span (Set.mem_singleton 9)

private theorem j_sq : J ^ 2 = ⊥ := by
  rw [J, Ideal.span_singleton_pow, show (9 : R) ^ 2 = 0 by decide, Ideal.span_singleton_zero]

private theorem i_sq : I ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change a.1 ∈ J ∧ a.2 ∈ J at ha
  change b.1 ∈ J ∧ b.2 ∈ J at hb
  have left : a.1 * b.1 ∈ J ^ 2 := by simpa only [pow_two] using Ideal.mul_mem_mul ha.1 hb.1
  have right : a.2 * b.2 ∈ J ^ 2 := by simpa only [pow_two] using Ideal.mul_mem_mul ha.2 hb.2
  rw [j_sq, Ideal.mem_bot] at left right
  exact Ideal.mem_bot.mpr (Prod.ext left right)

private def q (_ : Bool) : (R × R) ⧸ I := mk I ((3, 6) : R × R)
private abbrev Fiber := WordZeroLift 2 I q

private def base : Fiber := ⟨fun _ ↦ (3, 6), fun _ ↦ rfl, fun _ ↦ by
  rw [Fin.prod_univ_three]
  apply Prod.ext
  · change (3 : R) * 3 * 3 = 0
    decide
  · change (6 : R) * 6 * 6 = 0
    decide⟩

private def retained : Fiber := ⟨fun _ ↦ (12, 6), fun _ ↦ by
  change mk I (12, 6) = mk I (3, 6)
  rw [← sub_eq_zero, ← map_sub, eq_zero_iff_mem]
  change (9 : R) ∈ J ∧ (0 : R) ∈ J
  exact ⟨nine_mem, J.zero_mem⟩,
  fun _ ↦ by
    rw [Fin.prod_univ_three]
    apply Prod.ext
    · change (12 : R) * 12 * 12 = 0
      decide
    · change (6 : R) * 6 * 6 = 0
      decide⟩

private def killed : Fiber := ⟨fun _ ↦ (3, 15), fun _ ↦ by
  change mk I (3, 15) = mk I (3, 6)
  rw [← sub_eq_zero, ← map_sub, eq_zero_iff_mem]
  change (0 : R) ∈ J ∧ (9 : R) ∈ J
  exact ⟨J.zero_mem, nine_mem⟩,
  fun _ ↦ by
    rw [Fin.prod_univ_three]
    apply Prod.ext
    · change (3 : R) * 3 * 3 = 0
      decide
    · change (15 : R) * 15 * 15 = 0
      decide⟩

private abbrev m (x : Fiber) := mapWordZeroLift f hf x
private abbrev d := mapWordZeroDirections f hf 2 base.1
private abbrev source := wordZeroLiftTranslation i_sq base
private abbrev target := wordZeroLiftTranslation j_sq (m base)
private abbrev t := source.symm retained
private abbrev u := source.symm killed

/-- The base lift is genuinely cubic, not pairwise square-zero. -/
example : (m base).1 false * (m base).1 true ≠ 0 := (by decide : (3 : R) * 3 ≠ 0)

example (i : Bool) : (t.1 i : R × R) = (9, 0) := by
  rw [wordZeroLiftTranslation_symm_apply]
  cases i <;> apply Prod.ext <;> decide

example (i : Bool) : (u.1 i : R × R) = (0, 9) := by
  rw [wordZeroLiftTranslation_symm_apply]
  cases i <;> apply Prod.ext <;> decide

example (i : Bool) : ((d t).1 i : R) = 9 := by
  rw [mapWordZeroDirections_apply, wordZeroLiftTranslation_symm_apply]
  cases i <;> decide

example (i : Bool) : ((d u).1 i : R) = 0 := by
  rw [mapWordZeroDirections_apply, wordZeroLiftTranslation_symm_apply]
  cases i <;> decide

example : ¬ Function.Injective f := by
  intro h
  have he : ((0, 9) : R × R) = (0, 0) := h rfl
  exact (by decide : (9 : R) ≠ 0) (congrArg Prod.snd he)

example (i : Bool) : (m (source t)).1 i = 12 := by
  rw [mapWordZeroLift_apply, wordZeroLiftTranslation_apply, wordZeroLiftTranslation_symm_apply]
  cases i <;> decide

example (i : Bool) : (target (d t)).1 i = 12 := by
  refine (wordZeroLiftTranslation_apply j_sq (m base) (d t) i).trans ?_
  change f (base.1 i) + ((d t).1 i : R) = 12
  rw [mapWordZeroDirections_apply, wordZeroLiftTranslation_symm_apply]
  cases i <;> decide

example : m (source t) = target (d t) := map_wordZeroLiftTranslation f hf i_sq j_sq base t

example (i : Bool) : ((target.symm (m retained)).1 i : R) = 9 := by
  rw [wordZeroLiftTranslation_symm_apply, mapWordZeroLift_apply, mapWordZeroLift_apply]
  cases i <;> decide

example : d t = target.symm (m retained) :=
  map_wordZeroLiftTranslation_symm f hf i_sq j_sq base retained

example (i : Bool) :
    (((wordZeroLiftTranslation j_sq (m retained)).symm (m base)).1 i : R) = -9 := by
  rw [wordZeroLiftTranslation_symm_apply, mapWordZeroLift_apply, mapWordZeroLift_apply]
  cases i <;> decide

end HigherOrderTupleLiftMapTest
