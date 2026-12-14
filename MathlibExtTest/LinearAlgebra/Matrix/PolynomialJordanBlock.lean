/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PolynomialJordanBlock
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module LinearMap Polynomial
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

noncomputable section

-- A genuinely nonconstant cofactor: p(1) = 7 and the local order is two, although deg p = 3.
-- The nullities 0,2,4,5 give exactly one size-two and one size-three block, not a single block.
private abbrev p : ℚ[X] := (X + C 1) * (X - C 1) ^ 2 + C 7

example : let J := (jordanBlock 5 (1 : ℚ)).mulVecLin
    let B := aeval J p - (7 : ℚ) • 1
    let n (k : ℕ) := finrank ℚ (ker (B ^ k))
    (n 0, n 1, n 2, n 3) = (0, 2, 4, 5) ∧
      (n 2 - n 1) - (n 3 - n 2) = 1 ∧ (n 3 - n 2) - (n 4 - n 3) = 1 := by
  intro J B n
  have he : p.eval 1 = 7 := by norm_num [p]
  have hp : 0 < p.natDegree := by
    rw [show p = _ from rfl, natDegree_add_C,
      natDegree_mul (X_add_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow,
      natDegree_X_add_C, natDegree_X_sub_C]; norm_num
  have hmult : (p - C (p.eval 1)).rootMultiplicity 1 = 2 := by
    rw [he]; change ((X + C 1) * (X - C 1) ^ 2 + C 7 - C 7 : ℚ[X]).rootMultiplicity 1 = 2
    rw [add_sub_cancel_right, rootMultiplicity_mul_X_sub_C_pow (X_add_C_ne_zero _),
      rootMultiplicity_eq_zero (by norm_num [IsRoot])]
  obtain ⟨_, _, hnull, _, hcnt⟩ :=
    Matrix.jordanBlock_aeval_nullity_profile (m := 5) (by decide) 1 p hp
  rw [hmult, he] at hnull hcnt
  change ∀ k, n k = min 5 (2 * k) at hnull
  exact ⟨by rw [hnull 0, hnull 1, hnull 2, hnull 3]; decide,
    by simpa using hcnt 1, by simpa using hcnt 2⟩

-- Order seven exceeds the size of a three-dimensional block: all three blocks have size one.
example : let J := (jordanBlock 3 (0 : ℚ)).mulVecLin
    J ^ 7 = 0 ∧ finrank ℚ (ker (J ^ 7)) = 3 := by
  intro J
  let p : ℚ[X] := X ^ 7
  have hp : 0 < p.natDegree := by simp [p]
  have hmult : (p - C (p.eval 0)).rootMultiplicity 0 = 7 := by
    simpa [p] using (rootMultiplicity_X_sub_C_pow (0 : ℚ) 7)
  obtain ⟨_, _, hnull, _, _⟩ :=
    Matrix.jordanBlock_aeval_nullity_profile (m := 3) (by decide) 0 p hp
  have hb : (aeval J p - p.eval 0 • 1) ^ 1 = J ^ 7 := by simp [p]
  have hr : finrank ℚ (ker (J ^ 7)) = 3 := calc
    _ = _ := congrArg (fun f : End ℚ (Fin 3 → ℚ) => finrank ℚ (ker f)) hb.symm
    _ = 3 := by rw [hmult] at hnull; exact hnull 1
  exact ⟨LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (hr.trans (Module.finrank_fin_fun ℚ).symm)), hr⟩

-- In characteristic two the squaring map at 1 has local order two, not one. A size-four block
-- therefore splits into two equal size-two blocks (zero remainder).
example : let J := (jordanBlock 4 (1 : ZMod 2)).mulVecLin
    let B := J ^ 2 - 1
    finrank (ZMod 2) (ker B) = 2 ∧ B ^ 2 = 0 := by
  intro J B
  let p : (ZMod 2)[X] := X ^ 2
  have hp : 0 < p.natDegree := by simp [p]
  have he : p.eval 1 = 1 := by simp [p]
  have hpoly : p - C (p.eval 1) = (X - C 1) ^ 2 := by
    rw [he]; change X ^ 2 - C 1 = (X - C 1) ^ 2
    rw [sub_sq]; simp [CharTwo.two_eq_zero, sub_eq_add_neg, CharTwo.neg_eq]
  have hmult : (p - C (p.eval 1)).rootMultiplicity 1 = 2 :=
    hpoly ▸ rootMultiplicity_X_sub_C_pow _ _
  obtain ⟨_, _, hnull, _, _⟩ :=
    Matrix.jordanBlock_aeval_nullity_profile (m := 4) (by decide) 1 p hp
  have hb : aeval J p - p.eval 1 • 1 = B := by simp [p, B]
  rw [hmult] at hnull
  have hker (k : ℕ) : finrank (ZMod 2) (ker (B ^ k)) = min 4 (2 * k) := calc
    _ = _ := congrArg (fun f : End (ZMod 2) (Fin 4 → ZMod 2) =>
      finrank (ZMod 2) (ker (f ^ k))) hb.symm
    _ = _ := hnull k
  have h1 : finrank (ZMod 2) (ker B) = 2 :=
    (congrArg (fun f : End (ZMod 2) (Fin 4 → ZMod 2) => finrank (ZMod 2) (ker f))
      (pow_one B).symm).trans (hker 1)
  exact ⟨h1, LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((hker 2).trans (Module.finrank_fin_fun (ZMod 2)).symm))⟩
