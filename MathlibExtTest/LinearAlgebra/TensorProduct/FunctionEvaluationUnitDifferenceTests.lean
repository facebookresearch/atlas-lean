/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationUnitDifference
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Unit-difference separation over rings with zero divisors

Over `ZMod 2 × ZMod 3`, equal first components allow distinct values but prevent a unit
difference. Over `ZMod 6`, two coordinate functions taking adjacent residues generate
singleton indicators on Boolean pairs.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationUnitDifferenceTest

private abbrev R := ZMod 2 × ZMod 3

private def sameFirst : Subalgebra R (Bool → R) where
  carrier := { f | (f false).1 = (f true).1 }
  mul_mem' hf hg := by
    change _ * _ = _ * _
    rw [hf, hg]
  add_mem' hf hg := by
    change _ + _ = _ + _
    rw [hf, hg]
  algebraMap_mem' _ := rfl

private def nonunitSeparator : sameFirst := ⟨fun x ↦ if x then (0, 1) else (0, 0), rfl⟩

example : nonunitSeparator.val true ≠ nonunitSeparator.val false := by decide

private def outsideFirst (x : Bool) : R := if x then (1, 0) else (0, 0)

private theorem outsideFirst_not_mem : outsideFirst ∉ sameFirst := by
  intro h
  change (0 : ZMod 2) = 1 at h
  exact zero_ne_one h

example : sameFirst ≠ ⊤ := by
  intro ht
  apply outsideFirst_not_mem
  rw [ht]
  trivial

example (f : sameFirst) : ¬ IsUnit (f.val false - f.val true) := by
  intro hf
  have hzero : (RingHom.fst (ZMod 2) (ZMod 3)) (f.val false - f.val true) = 0 := by
    change (f.val false).1 - (f.val true).1 = 0
    exact sub_eq_zero.mpr f.property
  have h := hf.map (RingHom.fst (ZMod 2) (ZMod 3))
  exact not_isUnit_zero (hzero ▸ h)

private abbrev K := ZMod 6
private abbrev Point := Bool × Bool

private def firstCoordinate (p : Point) : K := if p.1 then 4 else 5
private def secondCoordinate (p : Point) : K := if p.2 then 2 else 1
private def generated : Subalgebra K (Point → K) :=
  Algebra.adjoin K ({firstCoordinate, secondCoordinate} : Set (Point → K))

private theorem first_mem : firstCoordinate ∈ generated :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem second_mem : secondCoordinate ∈ generated :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem adjacent_difference (a b : Bool) (h : a ≠ b) :
    IsUnit ((if a then (4 : K) else 5) - (if b then 4 else 5)) ∧
    IsUnit ((if a then (2 : K) else 1) - (if b then 2 else 1)) := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact ⟨isUnit_one, isUnit_one.neg⟩
  · exact ⟨isUnit_one.neg, isUnit_one⟩
  · exact (h rfl).elim

private theorem unit_separation (x y : Point) (h : x ≠ y) :
    ∃ f : generated, IsUnit (f.val x - f.val y) := by
  by_cases hfirst : x.1 = y.1
  · have hsecond : x.2 ≠ y.2 := fun hh ↦ h (Prod.ext hfirst hh)
    exact ⟨⟨secondCoordinate, second_mem⟩, (adjacent_difference _ _ hsecond).2⟩
  · exact ⟨⟨firstCoordinate, first_mem⟩, (adjacent_difference _ _ hfirst).1⟩

example : generated = ⊤ := (generated.eq_top_iff_unit_difference).mpr unit_separation

private def indicator : generated :=
  (⟨firstCoordinate, first_mem⟩ - algebraMap K generated 4) *
    (⟨secondCoordinate, second_mem⟩ - algebraMap K generated 1)

example : firstCoordinate (false, true) = 5 ∧ secondCoordinate (false, true) = 2 ∧
    indicator.val (false, true) = 1 ∧ indicator.val (false, false) = 0 ∧
    indicator.val (true, true) = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : Function.Bijective (generated.tensorEvalPi (K × K)) :=
  generated.tensorEvalPi_bijective_of_unit_difference unit_separation (K × K)

example : generated.tensorEvalPi (K × K) (indicator ⊗ₜ[K] ((2, 4) : K × K)) (false, true) =
    (2, 4) ∧
    generated.tensorEvalPi (K × K) (indicator ⊗ₜ[K] ((2, 4) : K × K)) (true, true) = 0 := by
  constructor
  · rw [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
    exact one_smul K _
  · rw [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
    exact zero_smul K _

private def oppositeIndicator : generated :=
  (algebraMap K generated 5 - ⟨firstCoordinate, first_mem⟩) *
    (algebraMap K generated 2 - ⟨secondCoordinate, second_mem⟩)

private def profile (p : Point) : K × K :=
  if p = (false, true) then (2, 4) else if p = (true, false) then (5, 1) else 0

private def profileTensor : generated ⊗[K] (K × K) :=
  indicator ⊗ₜ[K] ((2, 4) : K × K) + oppositeIndicator ⊗ₜ[K] ((5, 1) : K × K)

example : generated.tensorEvalPi (K × K) profileTensor = profile := by
  funext p
  change (generated.tensorEval (K × K) p) profileTensor = profile p
  rw [profileTensor, map_add, Subalgebra.tensorEval_tmul, Subalgebra.tensorEval_tmul]
  have firstRead : indicator.val p = if p = (false, true) then 1 else 0 := by
    rcases p with ⟨x, y⟩
    cases x <;> cases y <;> rfl
  have secondRead : oppositeIndicator.val p = if p = (true, false) then 1 else 0 := by
    rcases p with ⟨x, y⟩
    cases x <;> cases y <;> rfl
  rw [firstRead, secondRead]
  rcases p with ⟨x, y⟩
  cases x <;> cases y <;> simp [profile]

example (S : Subalgebra K (Empty → K)) : S = ⊤ :=
  S.eq_top_iff_unit_difference.mpr fun x ↦ x.elim

end FunctionEvaluationUnitDifferenceTest
