/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for decomposition of finite multiple zeta values

Concrete consequences of the decomposition for an empty index and an index of weight zero.

Source: Shin-ichiro Seki, *Regular Primes, Non-Wieferich Primes, and Finite
Multiple Zeta Values of Level N*, INTEGERS 24 (2024), Article A22 (arXiv:2310.06809).
-/

namespace MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd

open Filter MetaMathlibExt

private lemma empty (p N : ℕ) (k : Fin 0 → ℕ) (a : Fin 0 → ZMod N) :
    coloredFiniteMZV p N k a = 1 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  have h (m : Fin 0 → Fin p) :
      (∀ i j, i < j → m i < m j) ∧ (∀ i, 0 < (m i : ℕ)) ∧
        some (fun i => ((m i : ℕ) : ZMod N)) = some a :=
    ⟨fun i => i.elim0, fun i => i.elim0, congrArg some (Subsingleton.elim _ _)⟩
  simp [h]

private lemma mono_one {r : ℕ} (i : Fin 1 → Fin r) : Monotone i := by
  intro a b _
  have h : a = b := Subsingleton.elim _ _
  subst b
  rfl

private lemma sum_one (r p : ℕ) (f : (Fin 1 → Fin r) → ZMod p) :
    (∑ i, f i) = ∑ a : Fin r, f (fun _ => a) := by
  apply Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Fin r))
  intro i
  congr 1
  funext t
  exact congrArg i (Subsingleton.elim _ _)

private lemma zero_depth_congr (p N r s : ℕ) (h : r = s) (a : ZMod N) :
    coloredFiniteMZV p N (fun _ : Fin r => 0) (fun _ => a) =
      coloredFiniteMZV p N (fun _ : Fin s => 0) (fun _ => a) := by
  subst s
  rfl

private lemma singleton_piece (p N : ℕ) (a : ZMod N) :
    coloredFiniteMZV p N
      (fun _ : Fin ((([0] : List ℕ).drop 0).take 1).length => 0) (fun _ => a) =
        coloredFiniteMZV p N (fun _ : Fin 1 => 0) (fun _ => a) := by
  apply zero_depth_congr
  simp

example : ∀ᶠ p in atTop, p.Prime →
    coloredFiniteMZV p 1 (fun t : Fin 0 => ([] : List ℕ).get t) 0 =
      coloredFiniteMZV p 2 (fun t : Fin 0 => ([] : List ℕ).get t) 0 *
        coloredFiniteMZV p 2 (fun t : Fin 0 => ([] : List ℕ).get t)
          (fun _ => -(p : ZMod 2)) := by
  simpa [mono_one, Fin.prod_univ_two, Pi.zero_def] using
    coloredFiniteMZV_one_eq_pow_mul_sum_prod (N := 2) (by decide) []

example : ∀ᶠ p in atTop, p.Prime →
    coloredFiniteMZV p 1 (fun _ : Fin 1 => 0) 0 =
      coloredFiniteMZV p 2 (fun _ : Fin 1 => 0) 0 +
        coloredFiniteMZV p 2 (fun _ : Fin 1 => 0) (fun _ => -(p : ZMod 2)) := by
  have h := coloredFiniteMZV_one_eq_pow_mul_sum_prod (N := 2) (by decide) [0]
  simpa [mono_one, sum_one, Fin.prod_univ_two, Fin.sum_univ_two, empty, Pi.zero_def,
    singleton_piece, add_comm] using h

-- At level 2, the first open interval for p = 5 contains exactly 1 and 2.
-- The sum of their inverses is 1 + 3 = 4 in ZMod 5.
open scoped Classical in
example :
    (∑ m ∈ (Finset.univ : Finset (Fin 1 → Fin 5)).filter
        (fun m : Fin 1 → Fin 5 => StrictMono m ∧
          ∀ i, 0 < 2 * (m i : ℕ) ∧ 2 * (m i : ℕ) < 5),
      ∏ i, (((m i : ℕ) : ZMod 5)⁻¹) ^ (1 : ℕ)) = 4 := by
  rw [Finset.sum_filter, sum_one]
  calc
    _ = ∑ a : Fin 5, if 0 < 2 * (a : ℕ) ∧ 2 * (a : ℕ) < 5 then
          ((a : ℕ) : ZMod 5)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have hmono : StrictMono (fun _ : Fin 1 => a) := fun i j hij =>
        ((ne_of_lt hij) (Subsingleton.elim i j)).elim
      apply if_congr
      · simp [hmono]
      · simp
      · rfl
    _ = 4 := by decide +kernel

-- The color at j = 0 selects residues 2 and 4. Their inverses sum to 3 + 4 = 2 mod 5,
-- so the factor 2¹ scales the colored sum to 4 independently of the interval theorem.
example :
    coloredFiniteMZV 5 2 (fun _ : Fin 1 => 1) (fun _ => -(0 : ZMod 2) * 5) = 2 ∧
      (2 : ZMod 5) ^ (∑ _ : Fin 1, (1 : ℕ)) *
        coloredFiniteMZV 5 2 (fun _ : Fin 1 => 1) (fun _ => -(0 : ZMod 2) * 5) = 4 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  decide +kernel

-- Client of the public interval theorem at depth one and at the first level-two block.
open scoped Classical in
example : ∀ᶠ p in atTop, p.Prime →
    (∑ m ∈ (Finset.univ : Finset (Fin 1 → Fin p)).filter
        (fun m : Fin 1 → Fin p => StrictMono m ∧
          ∀ i, 0 < 2 * (m i : ℕ) ∧ 2 * (m i : ℕ) < p),
      ((m 0 : ℕ) : ZMod p)⁻¹) =
      2 * coloredFiniteMZV p 2 (fun _ : Fin 1 => 1) (fun _ => 0) := by
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one, pow_one, zero_mul, Nat.cast_zero, neg_zero,
    zero_add, one_mul, Nat.cast_ofNat] using
    sum_Ioo_eq_pow_mul_coloredFiniteMZV (N := 2) (j := 0) (by decide) (by decide)
      (fun _ : Fin 1 => 1)

end MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
