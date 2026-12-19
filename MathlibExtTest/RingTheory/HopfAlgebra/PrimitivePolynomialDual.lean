/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.PrimitivePolynomialDual.Exterior
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

noncomputable section

open Polynomial WithConv TensorProduct TrivSqZeroExt PrimitivePolynomialDual
open scoped PrimitivePolynomialDual TensorProduct

-- At total degree five the coefficient is 10, not 1. It is read linearly on a nonmonomial.
example : (reader ℤ 2 * reader ℤ 3) (C (-3) * X ^ 5 + X ^ 7) = -30 := by
  rw [reader_mul]
  change (Nat.choose 5 2 : ℤ) * (C (-3) * X ^ 5 + X ^ 7 : ℤ[X]).coeff 5 = _
  simp [coeff_X_pow, show Nat.choose 5 2 = 10 by decide]

-- The unrestricted dual contains evaluation at one, which has value one in every degree.
example : toConv (aeval (1 : ℤ)).toLinearMap ∉ finiteDual ℤ := by
  rintro ⟨n, hn⟩; have h := hn (n + 1) (Nat.lt_succ_self n)
  change aeval (1 : ℤ) ((X : ℤ[X]) ^ (n + 1)) = 0 at h; simp at h

-- No cancellation of 2! is possible over Z/4. The first square is nonzero but twice it is zero.
example : let a := alpha (ZMod 4) 1
    a ^ 2 ≠ 0 ∧ (2 : ℕ) • a ^ 2 = 0 := by
  intro a
  have h : a ^ 2 = (2 : ℕ) • alpha (ZMod 4) 2 := (pow_two a).trans (alpha_mul (ZMod 4) 1 1)
  rw [h]; constructor
  · intro hz; have e := congrArg (fun z : finiteDual (ZMod 4) => z.val (X ^ 2)) hz
    change 2 • reader (ZMod 4) 2 (X ^ 2) = 0 at e
    rw [reader_power] at e; exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) e
  · apply Subtype.ext; apply dual_ext; intro n
    change 2 • (2 • reader (ZMod 4) 2 (X ^ n)) = 0
    rw [reader_power]; split_ifs <;> decide

-- Over the integers the sign distinguishes the two orders on actual pure tensors.
example : let e := Odd.tensorCoordinates ℤ
    e (Odd.right ℤ ^ 3 * Odd.left ℤ) = -((X : ℤ[X]) ⊗ₜ[ℤ] ((X : ℤ[X]) ^ 3)) := by
  intro e; rw [← pow_one (Odd.left ℤ), Odd.koszul_swap]; simp only [Nat.reduceMod, and_self,
    ↓reduceIte, map_neg]; exact congrArg Neg.neg (by simpa using Odd.tensorCoordinates_pure ℤ 1 3)

-- A product of odd coefficient functionals vanishes even over a ring where two is nonzero.
example (i j : ℕ) :
    Odd.exteriorEquiv ℤ (ExteriorAlgebra.ι ℤ (1 : ℤ) ⊗ₜ[ℤ] gamma ℤ i) *
      Odd.exteriorEquiv ℤ (ExteriorAlgebra.ι ℤ (1 : ℤ) ⊗ₜ[ℤ] gamma ℤ j) = 0 := by
  rw [Odd.exterior_odd, Odd.exterior_odd, inr_mul_inr]

-- At degrees 3 and 4 the odd-transpose coefficient of X^7 is choose(3,1)=3, not choose(7,3).
example : let a := Odd.exteriorEquiv ℤ (ExteriorAlgebra.ι ℤ (1 : ℤ) ⊗ₜ[ℤ] gamma ℤ 1)
    let b := Odd.exteriorEquiv ℤ (1 ⊗ₜ[ℤ] gamma ℤ 2)
    Odd.functional ℤ (a * b) (X ^ 7) = 3 := by
  intro a b; dsimp only [a, b]; rw [Odd.exterior_odd, Odd.exterior_even,
    show 7 = 2 * 3 + 1 by decide, Odd.functional_odd]
  rw [DualNumber.snd_mul]; simp only [fst_inr, snd_inl, zero_mul, zero_add, snd_inr, fst_inl]
  rw [alpha_mul]; change (3 : ℤ) * reader ℤ 3 (X ^ 3) = 3; rw [reader_power]; decide

-- The characteristic-two comparison preserves all polynomial values, not just X.
example (a b : Odd.Model (ZMod 2)) (p : (ZMod 2)[X]) :
    ((Odd.characteristicTwo (ZMod 2) (by decide) a *
      Odd.characteristicTwo (ZMod 2) (by decide) b).val p) =
      Odd.tensorRead (ZMod 2) a b (Odd.signedDiagonal (ZMod 2) p) := by
  rw [← map_mul, Odd.characteristicTwo_apply]
  exact LinearMap.congr_fun (Odd.product_functional (ZMod 2) a b) p

-- An arbitrary scalar multiple of the generating line uses its nth power.
example : (evenEquiv ℤ (DividedPowerAlgebra.dp ℤ 3 (-2 : ℤ))).val (X ^ 3) = -8 := by
  rw [evenEquiv_dp]
  change (-2 : ℤ) ^ 3 * reader ℤ 3 (X ^ 3) = _; rw [reader_power]; decide

-- Pure odd-odd contributions disappear in the signed diagonal, unlike the even model over ℤ.
example : let f : Odd.Model ℤ := inr (alpha ℤ 0)
    Odd.tensorRead ℤ f f (Odd.signedDiagonal ℤ (X ^ 2)) = 0 ∧
      (reader ℤ 1 * reader ℤ 1) (X ^ 2) = 2 := by
  intro f; constructor
  · rw [← Odd.product_power ℤ f f]; change Odd.functional ℤ (inr _ * inr _) _ = _
    rw [inr_mul_inr, show 2 = 2 * 1 by decide, Odd.functional_even]; rfl
  · rw [reader_mul]; change (2 : ℤ) * reader ℤ 2 (X ^ 2) = 2; rw [reader_power]; decide

-- The two tensor labels read different degrees even when the coefficients have torsion.
example : let a := Odd.exteriorEquiv (ZMod 4) (1 ⊗ₜ[ZMod 4] gamma (ZMod 4) 2)
    let b := Odd.exteriorEquiv (ZMod 4) (ExteriorAlgebra.ι (ZMod 4) 1 ⊗ₜ[ZMod 4] gamma (ZMod 4) 2)
    Odd.functional (ZMod 4) a (X ^ 4 + X ^ 7) = 1 ∧
      Odd.functional (ZMod 4) b (X ^ 4 + X ^ 5) = 1 := by
  intro a b; dsimp only [a, b]
  simp only [map_add, Odd.read_even_generator, Odd.read_odd_generator]; decide
