/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroTupleLiftFaithfullyFlatDescent
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-!
Two classes in iterated dual numbers descend along the diagonal algebra into the product ring.
One chosen representative has a nonzero mixed product, and the lift in the extension is allowed
an independent correction in its second component.
-/

noncomputable section

open Ideal Ideal.Quotient

namespace SquareZeroTupleLiftFaithfullyFlatDescentTest

private abbrev Inner := DualNumber ℚ
private abbrev A := DualNumber Inner
private abbrev B := A × A

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing A := TrivSqZeroExt.commRing
local instance : Module.Free A B :=
  Module.Free.of_basis ((Module.Basis.singleton Unit A).prod (Module.Basis.singleton Unit A))

private abbrev I : Ideal A := TrivSqZeroExt.kerIdeal Inner Inner
private abbrev J : Ideal B := I.map (algebraMap A B)
private theorem hI : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _

private def inner : Inner := TrivSqZeroExt.inr 1
private def eps : A := TrivSqZeroExt.inl inner
private def eta : A := TrivSqZeroExt.inr 1
private def delta : A := TrivSqZeroExt.inr inner

private theorem inner_sq : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
private theorem eps_sq : eps * eps = 0 := by
  rw [eps, TrivSqZeroExt.inl_mul_inl, inner_sq, TrivSqZeroExt.inl_zero]
private theorem eps_delta : eps * delta = 0 := by
  rw [eps, delta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, inner_sq, TrivSqZeroExt.inr_zero]
private theorem delta_sq : delta * delta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem eta_mem : eta ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem delta_mem : delta ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl

private def reps (i : Bool) : A := if i then 2 * eps else eps + eta
private abbrev classes (i : Bool) := mk I (reps i)
private abbrev mapClass : A ⧸ I →+* B ⧸ J :=
  Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map

example : ((0, 1) : B) ∉ Set.range (algebraMap A B) := by
  rintro ⟨a, ha⟩
  have h₀ : a = 0 := congrArg (_root_.Prod.fst : B → A) ha
  have h₁ : a = 1 := congrArg (_root_.Prod.snd : B → A) ha
  exact zero_ne_one (h₀.symm.trans h₁)

private def readBase : A ⧸ I →+* Inner :=
  Ideal.Quotient.lift I (TrivSqZeroExt.fstHom Inner Inner Inner).toRingHom fun _ h ↦ h

private def readExtended : B ⧸ J →+* Inner :=
  readBase.comp (Ideal.quotientMap I (RingHom.fst A A) (Ideal.map_le_iff_le_comap.mpr fun _ h ↦ h))

private theorem readExtended_mk (b : B) : readExtended (mk J b) = b.1.fst := rfl

example : (readExtended (mapClass (classes false))).snd = (1 : ℚ) := by
  rw [Ideal.quotientMap_mk, readExtended_mk]
  change (eps + eta).fst.snd = 1
  simp [eps, eta, inner]

example : (readExtended (mapClass (classes true))).snd = (2 : ℚ) := by
  rw [Ideal.quotientMap_mk, readExtended_mk]
  change (2 * eps).fst.snd = 2
  rw [two_mul]
  norm_num [eps, inner]

private theorem eta_eps : eta * eps = delta := by
  rw [mul_comm, eps, eta, delta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

example : (reps false * reps true).snd.snd = (2 : ℚ) := by
  change ((eps + eta) * (2 * eps)).snd.snd = 2
  rw [two_mul, mul_add, add_mul eps eta, eps_sq, zero_add, eta_eps]
  norm_num [delta, inner]

private def extendedLift (i : Bool) : B :=
  if i then (2 * eps, 2 * eps + delta) else (eps, eps)

private theorem delta_in_second : ((0, delta) : B) ∈ J := by
  have hm := Ideal.mul_mem_left J ((0, 1) : B) (Ideal.mem_map_of_mem (algebraMap A B) delta_mem)
  change (0 * delta, 1 * delta) ∈ J at hm
  rwa [zero_mul, one_mul] at hm

private theorem extendedLift_residue (i : Bool) : mk J (extendedLift i) = mapClass (classes i) := by
  rw [Ideal.quotientMap_mk, mk_eq_mk_iff_sub_mem]
  cases i
  · have hm : algebraMap A B eta ∈ J := Ideal.mem_map_of_mem _ eta_mem
    change ((eps - (eps + eta), eps - (eps + eta)) : B) ∈ J
    rw [sub_add_cancel_left]
    exact J.neg_mem hm
  · change ((2 * eps - 2 * eps, 2 * eps + delta - 2 * eps) : B) ∈ J
    rw [sub_self, add_sub_cancel_left]
    exact delta_in_second

private theorem extendedLift_products (i j : Bool) : extendedLift i * extendedLift j = 0 := by
  cases i <;> cases j <;> apply Prod.ext <;>
    simp [extendedLift, add_mul, mul_add, mul_comm delta eps, eps_sq, eps_delta, delta_sq,
      two_mul]

example : ((extendedLift true).2 - (extendedLift true).1).snd.snd = (1 : ℚ) := by
  change (2 * eps + delta - 2 * eps).snd.snd = 1
  rw [add_sub_cancel_left]
  rfl

example : (extendedLift false * extendedLift true).2.snd.snd = (0 : ℚ) := by
  change (eps * (2 * eps + delta)).snd.snd = 0
  rw [mul_add, two_mul, mul_add, eps_sq, eps_delta, add_zero, add_zero]
  rfl

example : ∃ b : Bool → A, (∀ i, mk I (b i) = classes i) ∧ ∀ i j, b i * b j = 0 :=
  exists_pairwise_sq_zero_lift_of_faithfullyFlat hI classes
    ⟨extendedLift, extendedLift_residue, extendedLift_products⟩

#print axioms Ideal.Quotient.exists_pairwise_sq_zero_lift_of_faithfullyFlat

end SquareZeroTupleLiftFaithfullyFlatDescentTest
