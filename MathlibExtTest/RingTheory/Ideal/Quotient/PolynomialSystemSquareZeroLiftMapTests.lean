/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Ideal.Quotient.PolynomialSystemSquareZeroLiftMap
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Prod

/-!
# Projection of a square-zero polynomial correction

Project from a pair of integer dual-number algebras to the first. The equations
have unequal defects in the two factors at the chosen representatives. The
projection preserves one nonzero correction and kills the other.
-/

open MvPolynomial

noncomputable section

namespace PolynomialSystemSquareZeroLiftMapTest

private abbrev E := TrivSqZeroExt ℤ ℤ
private abbrev A := E × E
private abbrev J := TrivSqZeroExt.kerIdeal ℤ ℤ
private abbrev I := J.prod J
private abbrev g := RingHom.fst E E
private def dual (a b : ℤ) : E := (a, b)

private theorem hg : I ≤ J.comap g := fun _ h ↦ ((Ideal.mem_prod J J).mp h).1
private theorem hJ : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℤ ℤ

private theorem hI : I ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro u hu v hv
  obtain ⟨hu₁, hu₂⟩ := (Ideal.mem_prod J J).mp hu
  obtain ⟨hv₁, hv₂⟩ := (Ideal.mem_prod J J).mp hv
  have zero_mul_of_mem {x y : E} (hx : x ∈ J) (hy : y ∈ J) : x * y = 0 := by
    have h := Ideal.mul_mem_mul hx hy
    rwa [← pow_two, hJ, Ideal.mem_bot] at h
  exact Prod.ext (zero_mul_of_mem hu₁ hv₁) (zero_mul_of_mem hu₂ hv₂)

private def F : Bool → MvPolynomial Bool A
  | false => X false * X true - C (dual 6 0, dual 35 0)
  | true => X false ^ 2 + X true - C (dual 7 0, dual 32 0)

private def a : Bool → A
  | false => (dual 2 1, dual 5 2)
  | true => (dual 3 0, dual 7 0)

private def b : Bool → A
  | false => (dual 2 0, dual 5 0)
  | true => (dual 3 0, dual 7 0)

private theorem dual_mem (n : ℤ) : dual 0 n ∈ J := by
  rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
  rfl

private def d : Bool → I
  | false => ⟨(dual 0 (-1), dual 0 (-2)), (Ideal.mem_prod J J).mpr ⟨dual_mem _, dual_mem _⟩⟩
  | true => 0

private theorem b_eq_corrected : b = fun i ↦ a i + (d i : A) := by
  funext i
  cases i <;> rfl

private theorem source_false : aeval a (F false) = (dual 0 3, dual 0 14) := by
  simp only [F, map_sub, map_mul, aeval_X, aeval_C]
  rfl

private theorem source_true : aeval a (F true) = (dual 0 4, dual 0 20) := by
  simp only [F, pow_two, map_sub, map_add, map_mul, aeval_X, aeval_C]
  rfl

private theorem target_false : aeval (g ∘ a) (map g (F false)) = dual 0 3 := by
  simp only [F, map_sub, map_mul, map_X, map_C, aeval_X, aeval_C]
  rfl

private theorem source_zero (j : Bool) : aeval b (F j) = 0 := by
  cases j <;> simp only [F, pow_two, map_sub, map_mul, map_add, aeval_X, aeval_C] <;> rfl

private theorem hmod (j : Bool) : Ideal.Quotient.mk I (aeval a (F j)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  cases j
  · rw [source_false]
    exact (Ideal.mem_prod J J).mpr ⟨dual_mem _, dual_mem _⟩
  · rw [source_true]
    exact (Ideal.mem_prod J J).mpr ⟨dual_mem _, dual_mem _⟩

private theorem same_quotient (i : Bool) :
    Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i) := by
  rw [b_eq_corrected, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (d i).property, add_zero]

private def lostCorrection : I :=
  ⟨(0, dual 0 (-2)), (Ideal.mem_prod J J).mpr ⟨J.zero_mem, dual_mem _⟩⟩

-- The source and target defects are evaluated independently in the original rings.
example : (aeval a (F false)).2.snd = 14 ∧
    (aeval (g ∘ a) (map g (F false))).snd = 3 ∧
    (squareZeroCorrectionMap g hg (d false) : E).snd = -1 ∧
    (lostCorrection : A).2.snd = -2 ∧ (squareZeroCorrectionMap g hg lostCorrection : E) = 0 := by
  rw [source_false, target_false]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def imageLift := polynomialSolutionLiftMap g hg F a ⟨b, same_quotient, source_zero⟩

-- This uses the mapped polynomials and the actual tuple, not transport of a zero equation.
example : aeval imageLift.val (map g (F false)) = 0 ∧
    aeval imageLift.val (map g (F true)) = 0 := by
  constructor
  · simp only [F, map_sub, map_mul, map_X, map_C, aeval_X, aeval_C]
    rfl
  · simp only [F, pow_two, map_sub, map_add, map_mul, map_X, map_C, aeval_X, aeval_C]
    rfl

example : Ideal.Quotient.mk J (imageLift.val false) = Ideal.Quotient.mk J (dual 2 0) ∧
    Ideal.Quotient.mk J (g (a false)) = Ideal.Quotient.mk J (dual 2 0) := by
  refine ⟨rfl, Ideal.Quotient.eq.mpr ?_⟩
  exact dual_mem 1

-- The Jacobian evaluations use the native derivatives of each polynomial independently.
example : (squareZeroJacobian I F a d false : A) = (dual 0 (-3), dual 0 (-14)) ∧
    (squareZeroJacobian J (fun j ↦ map g (F j)) (g ∘ a)
      (squareZeroCorrectionMap g hg ∘ d) false : E) = dual 0 (-3) := by
  constructor
  · rw [squareZeroJacobian_apply, Fintype.sum_bool]
    simp only [F, map_sub, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by decide : true ≠ false),
      pderiv_X_of_ne (by decide : false ≠ true), pderiv_C, one_mul, zero_mul, mul_one,
      mul_zero, add_zero, zero_add, sub_zero, aeval_X]
    rfl
  · rw [squareZeroJacobian_apply, Fintype.sum_bool]
    simp only [F, map_sub, map_mul, map_X, map_C, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : true ≠ false), pderiv_X_of_ne (by decide : false ≠ true),
      pderiv_C, one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero, aeval_X]
    rfl

example : squareZeroJacobian J (fun j ↦ map g (F j)) (g ∘ a)
    (squareZeroCorrectionMap g hg ∘ d) false =
      squareZeroCorrectionMap g hg (squareZeroJacobian I F a d false) :=
  squareZeroJacobian_map g hg F a d false

example : aeval (fun i ↦ g (a i) + (squareZeroCorrectionMap g hg (d i) : E)) (map g (F true)) =
    g (aeval a (F true) + (squareZeroJacobian I F a d true : A)) :=
  aeval_map_corrected g hg hI F a d true

end PolynomialSystemSquareZeroLiftMapTest
