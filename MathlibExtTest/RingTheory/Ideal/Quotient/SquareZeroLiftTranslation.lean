/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLiftTranslation
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-!
For the ideal given by the square-zero module `(ℚ[ε])²`, the directions `(ε,0)` and
`(0,ε)` are admissible, but `(1,0)` is not.
-/

open Ideal.Quotient

namespace SquareZeroLiftTranslationTest

private abbrev Inner := DualNumber ℚ
private abbrev V := Inner × Inner
private abbrev Outer := TrivSqZeroExt Inner V

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing Outer := TrivSqZeroExt.commRing

private abbrev J : Ideal Outer := TrivSqZeroExt.kerIdeal Inner V
private theorem hJ : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq Inner V

private def eps : Inner := TrivSqZeroExt.inr 1
private def base : Outer := TrivSqZeroExt.inl eps
private theorem eps_mul_eps : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _

private theorem base_sq : base ^ 2 = 0 := by
  rw [pow_two, base, TrivSqZeroExt.inl_mul_inl, eps_mul_eps, TrivSqZeroExt.inl_zero]

private abbrev residue := mk J base

example : residue ≠ 0 := by
  intro h
  have hm := (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner V base).mp (eq_zero_iff_mem.mp h)
  exact one_ne_zero (congrArg (fun x : Outer ↦ x.fst.snd) hm)

private def direction (w : V) : J :=
  ⟨TrivSqZeroExt.inr w, (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner V _).mpr rfl⟩

private theorem twice_base_mul (w : V) :
    (2 * base) * (direction w : Outer) =
      TrivSqZeroExt.inr (eps • w) + TrivSqZeroExt.inr (eps • w) := by
  change (2 * TrivSqZeroExt.inl eps) * TrivSqZeroExt.inr w = _
  rw [two_mul, add_mul, TrivSqZeroExt.inl_mul_inr]

private theorem first_smul : eps • ((eps, 0) : V) = 0 := by
  change (eps * eps, eps * 0) = ((0, 0) : V)
  rw [eps_mul_eps, mul_zero]

private theorem second_smul : eps • ((0, eps) : V) = 0 := by
  change (eps * 0, eps * eps) = ((0, 0) : V)
  rw [eps_mul_eps, mul_zero]

private theorem good_direction (w : V) (hw : eps • w = 0) :
    direction w ∈ squareZeroLiftDirections J base := by
  rw [mem_squareZeroLiftDirections, twice_base_mul, hw, TrivSqZeroExt.inr_zero, add_zero]

private theorem bad_direction : direction (1, 0) ∉ squareZeroLiftDirections J base := by
  intro h
  have hm := (mem_squareZeroLiftDirections (direction (1, 0))).mp h
  have hs : eps • ((1, 0) : V) = (eps, 0) := by
    change (eps * 1, eps * 0) = (eps, 0)
    rw [mul_one, mul_zero]
  rw [twice_base_mul, hs] at hm
  have hv := congrArg (fun a : Outer ↦ a.snd.1.snd) hm
  change (1 + 1 : ℚ) = 0 at hv
  norm_num at hv

private def b₀ : SquareZeroLift J residue := ⟨base, rfl, base_sq⟩

private def liftAt (w : V) (hw : eps • w = 0) : SquareZeroLift J residue :=
  ⟨base + TrivSqZeroExt.inr w, by
    change mk J (base + (direction w : Outer)) = mk J base
    rw [map_add, eq_zero_iff_mem.mpr (direction w).property, add_zero], by
    change (base + (direction w : Outer)) ^ 2 = 0
    rw [sq_add_of_mem_of_ideal_sq_eq_bot hJ base (direction w).property,
      base_sq, zero_add]
    exact (mem_squareZeroLiftDirections (direction w)).mp (good_direction w hw)⟩

private def b₁ := liftAt (eps, 0) first_smul
private def b₂ := liftAt (0, eps) second_smul

private def t₁ : squareZeroLiftDirections J b₀.val :=
  ⟨direction (eps, 0), good_direction _ first_smul⟩

private def t₂ : squareZeroLiftDirections J b₀.val :=
  ⟨direction (0, eps), good_direction _ second_smul⟩

example : squareZeroLiftTranslation hJ b₀ t₁ = b₁ ∧
    squareZeroLiftTranslation hJ b₀ t₂ = b₂ := ⟨Subtype.ext rfl, Subtype.ext rfl⟩

example : direction (1, 0) ∉ squareZeroLiftDirections J b₀.val := bad_direction

example : b₁ ≠ b₂ := by
  intro h
  have he := congrArg (fun b : SquareZeroLift J residue ↦ b.val.snd.1.snd) h
  norm_num [b₁, b₂, liftAt, base, eps] at he

private def readDirection (z : Outer) : ℚ × ℚ := (z.snd.1.snd, z.snd.2.snd)

example : readDirection ((squareZeroLiftTranslation hJ b₀).symm b₂).val.val = (0, 1) := by
  rw [squareZeroLiftTranslation_symm_apply_val]
  norm_num [readDirection, b₀, b₂, liftAt, base, eps]

example : readDirection ((squareZeroLiftTranslation hJ b₁).symm b₂).val.val = (-1, 1) := by
  rw [squareZeroLiftTranslation_change_base hJ b₀ b₁ b₂]
  simp only [squareZeroLiftTranslation_symm_apply_val]
  norm_num [readDirection, b₀, b₁, b₂, liftAt, base, eps]

example : squareZeroLiftDirections J b₁.val = squareZeroLiftDirections J b₂.val :=
  squareZeroLiftDirections_eq hJ (b₁.property.1.trans b₂.property.1.symm)

#print axioms Ideal.Quotient.squareZeroLiftTranslation
#print axioms Ideal.Quotient.squareZeroLiftTranslation_change_base

end SquareZeroLiftTranslationTest
