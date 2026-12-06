/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLift
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-! # Obstructed and corrected lifts of square-zero quotient elements -/

noncomputable section

open Ideal.Quotient

namespace SquareZeroLiftTest

section Modular

private def fourIdeal : Ideal (ZMod 8) := Ideal.span {4}
private def modFour : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)

private theorem fourIdeal_sq : fourIdeal ^ 2 = ⊥ := by
  rw [fourIdeal, Ideal.span_singleton_pow, show (4 : ZMod 8) ^ 2 = 0 by decide]
  exact Ideal.span_singleton_zero

private def quotientToFour : ZMod 8 ⧸ fourIdeal →+* ZMod 4 :=
  Ideal.Quotient.lift fourIdeal modFour (by
    intro a ha
    have h : fourIdeal ≤ RingHom.ker modFour :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by decide : modFour 4 = 0))
    exact h ha)

private def twoClass : {x : ZMod 8 ⧸ fourIdeal // x ^ 2 = 0} :=
  ⟨mk fourIdeal 2, by
    rw [← map_pow, show (2 : ZMod 8) ^ 2 = 4 by decide]
    exact eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 4))⟩

private theorem quotientToFour_mk (a : ZMod 8) : quotientToFour (mk fourIdeal a) = modFour a :=
  Ideal.Quotient.lift_mk fourIdeal modFour _

example : quotientToFour twoClass.1 = 2 :=
  (quotientToFour_mk 2).trans (by decide)

private theorem no_lift : ¬ ∃ b : ZMod 8, mk fourIdeal b = twoClass.1 ∧ b ^ 2 = 0 := by
  rintro ⟨b, hb, hb2⟩
  have hr : modFour b = 2 := by
    have h := congrArg quotientToFour hb
    change quotientToFour (mk fourIdeal b) = quotientToFour (mk fourIdeal 2) at h
    simpa only [quotientToFour_mk, show modFour 2 = 2 by decide] using h
  have impossible : ∀ b : ZMod 8, modFour b = 2 → b ^ 2 ≠ 0 := by decide
  exact impossible b hr hb2

example : (2 : ZMod 8) ^ 2 ∉ Set.range (fun t : fourIdeal ↦ (2 * 2) * (t : ZMod 8)) :=
  fun h ↦ no_lift ((exists_sq_zero_lift_iff_of_rep fourIdeal_sq twoClass 2 rfl).mpr h)

end Modular

section Dual

private abbrev Inner := DualNumber ℚ
private abbrev Outer := DualNumber Inner

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing Outer := TrivSqZeroExt.commRing

private def inner : Inner := TrivSqZeroExt.inr 1
private def eps : Outer := TrivSqZeroExt.inl inner
private def eta : Outer := TrivSqZeroExt.inr 1
private abbrev outerIdeal : Ideal Outer := TrivSqZeroExt.kerIdeal Inner Inner

private theorem eps_square : eps ^ 2 = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
  rw [pow_two]
  calc
    eps * eps = (TrivSqZeroExt.inl (inner * inner) : Outer) :=
      TrivSqZeroExt.inl_mul_inl Inner inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_mem : eta ∈ outerIdeal := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem outerIdeal_sq : outerIdeal ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _
private def etaCorrection : outerIdeal := ⟨eta, eta_mem⟩

private theorem actual_defect : (eps + eta) ^ 2 = (2 * eps) * eta := by
  rw [sq_add_of_mem_of_ideal_sq_eq_bot (A := Outer) (I := outerIdeal) outerIdeal_sq eps eta_mem,
    eps_square, zero_add]

example : (eps + eta) ^ 2 ≠ 0 := by
  intro h
  have hmul : (2 * eps) * eta = (TrivSqZeroExt.inr ((2 : Inner) * inner) : Outer) := by
    calc
      (2 * eps) * eta = (TrivSqZeroExt.inl ((2 : Inner) * inner) : Outer) * eta :=
        congrArg (· * eta) (TrivSqZeroExt.inl_mul_inl Inner 2 inner)
      _ = _ := by rw [eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  have hinner : (2 : Inner) * inner = (TrivSqZeroExt.inr (2 : ℚ) : Inner) := by
    change (TrivSqZeroExt.inl (2 : ℚ) : Inner) * TrivSqZeroExt.inr 1 = _
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  have hp := hinner ▸ (hmul.symm.trans (actual_defect.symm.trans h))
  have hread := congrArg (fun x : Outer ↦ x.snd.snd) hp
  change (2 : ℚ) = 0 at hread
  norm_num at hread

private theorem correction_eq : (2 * (eps + eta)) * (etaCorrection : Outer) = (eps + eta) ^ 2 := by
  rw [actual_defect]
  change (2 * (eps + eta)) * eta = (2 * eps) * eta
  have hz : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  rw [mul_add, add_mul, mul_assoc 2 eta eta, hz, mul_zero, add_zero]

private def epsClass : {x : Outer ⧸ outerIdeal // x ^ 2 = 0} :=
  ⟨mk outerIdeal eps, by rw [← map_pow, eps_square, map_zero]⟩

private theorem representative : mk outerIdeal (eps + eta) = epsClass.1 := by
  change mk outerIdeal (eps + eta) = mk outerIdeal eps
  rw [map_add, eq_zero_iff_mem.mpr eta_mem, add_zero]

example : epsClass.1 ≠ 0 := by
  intro h
  have hm : eps ∈ outerIdeal := eq_zero_iff_mem.mp h
  have hp := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mp hm
  have hread := congrArg (fun x : Outer ↦ x.fst.snd) hp
  change (1 : ℚ) = 0 at hread
  norm_num at hread

example : ∃ b : Outer, mk outerIdeal b = epsClass.1 ∧ b ^ 2 = 0 :=
  (exists_sq_zero_lift_iff_of_rep (A := Outer) (I := outerIdeal) outerIdeal_sq epsClass
    (eps + eta) representative).mpr ⟨etaCorrection, correction_eq⟩

example : (eps + eta - (etaCorrection : Outer)) = eps := by simp [etaCorrection]

example : mk outerIdeal (eps + eta - (etaCorrection : Outer)) = epsClass.1 ∧
    (eps + eta - (etaCorrection : Outer)) ^ 2 = 0 := by
  rw [← representative]
  exact sq_zero_correction (A := Outer) (I := outerIdeal) outerIdeal_sq (eps + eta)
    etaCorrection correction_eq

end Dual

end SquareZeroLiftTest
