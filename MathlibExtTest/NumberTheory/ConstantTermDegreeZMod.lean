/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermLinearRepresentation
import Mathlib.Tactic.NormNum

open MetaMathlibExt

noncomputable section

private abbrev monomial (n : ℤ) : AddMonoidAlgebra (ZMod (3 ^ 2)) (Fin 1 → ℤ) :=
  AddMonoidAlgebra.single (fun _ => n) 1

private theorem degree_monomial (n : ℤ) : laurentDeg (monomial n) = n.natAbs := by
  have h1 : (1 : ZMod (3 ^ 2)) ≠ 0 := by decide
  have hs : (monomial n).coeff.support = {fun _ => n} := by
    simp [AddMonoidAlgebra.coeff_single, h1]
  apply le_antisymm
  · rw [laurentDeg_le_iff, hs]
    simp
  · have hm : (fun _ : Fin 1 => n) ∈ (monomial n).coeff.support := by
      rw [hs]
      exact Finset.mem_singleton_self _
    exact (laurentDeg_le_iff (monomial n) _).mp le_rfl _ hm 0

private theorem times_monomial : monomial (-2) * monomial (-1) = monomial (-3) := by
  simp only [AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem cartier_monomial_multiple :
    laurentCartier 3 (monomial (-3)) = monomial (-1) := by
  ext j
  rw [coeff_laurentCartier (by decide)]
  have hScale : (fun _ : Fin 1 => (-3 : ℤ)) = 3 • j ↔ (fun _ : Fin 1 => (-1 : ℤ)) = j := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change -3 = 3 * j i at hi
      change -1 = j i
      omega
    · rintro rfl
      rfl
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hScale]

private theorem cartier_monomial_nonmultiple :
    laurentCartier 3 (monomial (-1)) = 0 := by
  ext j
  rw [coeff_laurentCartier (by decide)]
  have h : (fun _ : Fin 1 => (-1 : ℤ)) ≠ 3 • j := by
    intro h
    have hi := congrFun h 0
    change -1 = 3 * j 0 at hi
    omega
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h, ite_false,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private abbrev iterate (ks : List ℕ) :=
  ks.foldl (fun R k => laurentCartier 3 (monomial (-2) ^ k * R)) (monomial (-1))

-- Over Z/9Z, the digit 1 keeps x⁻¹: the product x⁻³ survives and its exponent is divided by 3.
example : laurentDeg (iterate [1, 1]) = 1 ∧
    max (laurentDeg (monomial (-2)) - 1) (laurentDeg (monomial (-1))) = 1 := by
  constructor
  · simp only [iterate, List.foldl_cons, List.foldl_nil, pow_one, times_monomial,
      cartier_monomial_multiple, degree_monomial]
    rfl
  · rw [degree_monomial, degree_monomial]
    decide

-- A final zero digit instead deletes x⁻¹, giving degree 0 against the same bound 1.
example : laurentDeg (iterate [1, 0]) = 0 := by
  simp only [iterate, List.foldl_cons, List.foldl_nil, pow_one, times_monomial,
    cartier_monomial_multiple, pow_zero, one_mul, cartier_monomial_nonmultiple]
  apply Nat.eq_zero_of_le_zero
  exact (laurentDeg_le_iff _ _).mpr (by simp)

example : laurentDeg (iterate [1, 1]) ≤
    max (laurentDeg (monomial (-2)) - 1) (laurentDeg (monomial (-1))) :=
  laurentDeg_foldl_laurentCartier_le_zmod (p := 3) (a := 2) (by decide)
    (monomial (-2)) (monomial (-1)) [1, 1] (by simp)
