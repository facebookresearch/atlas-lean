/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ConstantTermLinearRepresentationComplete

namespace MetaMathlibExt.ConstantTermLinearRepresentationCompleteTest

open AddMonoidAlgebra

private noncomputable def polyOnePlusX : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
  single 0 1 + single (fun _ => 1) 1

private theorem coeff_zero_polyOnePlusX_pow (n : ℕ) :
    (polyOnePlusX ^ n).coeff 0 = 1 := by
  have hnonneg : ∀ k : ℕ, ∀ j ∈ (polyOnePlusX ^ k).coeff.support, 0 ≤ j 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [pow_zero, one_def] at hj
      have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      simp [hj0]
    | succ k ih =>
      intro j hj
      rw [pow_succ, Finsupp.mem_support_iff] at hj
      have hmul : (polyOnePlusX ^ k * polyOnePlusX).coeff j =
          (polyOnePlusX ^ k).coeff j + (polyOnePlusX ^ k).coeff (j - fun _ => 1) := by
        simp [polyOnePlusX, mul_add, sub_eq_add_neg]
      rw [hmul] at hj
      by_cases h1 : (polyOnePlusX ^ k).coeff j ≠ 0
      · exact ih j (Finsupp.mem_support_iff.mpr h1)
      · have h2 : (polyOnePlusX ^ k).coeff (j - fun _ => 1) ≠ 0 := by
          intro h0
          exact hj (by simp [not_not.mp h1, h0])
        have hge := ih (j - fun _ => 1) (Finsupp.mem_support_iff.mpr h2)
        simp only [Pi.sub_apply] at hge
        omega
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, coeff_mul_apply_right, Finsupp.sum]
    have hsupp : polyOnePlusX.coeff.support ⊆ {0, fun _ => 1} := by
      refine Finsupp.support_add.trans ?_
      exact Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset
    rw [Finset.sum_subset hsupp (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
    have hne : (0 : Fin 1 → ℤ) ≠ fun _ => 1 := fun h => by
      have := congrFun h 0
      norm_num at this
    rw [Finset.sum_pair hne]
    have hneg : (polyOnePlusX ^ n).coeff (-(fun _ : Fin 1 => (1 : ℤ))) = 0 := by
      by_contra h
      have hge := hnonneg n (-(fun _ => 1)) (Finsupp.mem_support_iff.mpr h)
      norm_num at hge
    have hc0 : polyOnePlusX.coeff 0 = 1 := by
      simp [polyOnePlusX, hne.symm]
    simp [ih, hneg, hc0]

private noncomputable def polyXPlusXInv : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
  single (fun _ => 1) 1 + single (fun _ => -1) 1

private theorem coeff_zero_polyXPlusXInv : polyXPlusXInv.coeff 0 = 0 := by
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  have h2 : (fun _ : Fin 1 => (-1 : ℤ)) ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  simp [polyXPlusXInv, h1, h2]

-- Positive tests for `isLinearlyRecurrentSeq_const` and `isUniformlyRecurrentSeq`.
example : IsUniformlyRecurrentSeq (fun _ : ℕ => (5 : ℕ)) :=
  (isLinearlyRecurrentSeq_const 5).isUniformlyRecurrentSeq

-- Nonzero positive test for `isLinearlyRecurrentSeq_constantTerm_mod_prime_iff` (recurrent case).
example :
    IsLinearlyRecurrentSeq
      (fun n => ((polyOnePlusX ^ n * single 0 (2 : ℤ)).coeff 0 : ZMod 3)) := by
  have hQ : ∃ n, ¬ (3 : ℤ) ∣ (polyOnePlusX ^ n * single 0 (2 : ℤ)).coeff 0 :=
    ⟨0, by simp [one_def]⟩
  have hiff := (isLinearlyRecurrentSeq_constantTerm_mod_prime_iff (by decide : Nat.Prime 3)
    polyOnePlusX (single 0 2) hQ).1
  exact hiff.mpr fun n => by rw [coeff_zero_polyOnePlusX_pow n]; decide

-- Nonzero positive test for `isLinearlyRecurrentSeq_constantTerm_mod_prime_iff` (density-1 case).
example :
    ¬ IsLinearlyRecurrentSeq (fun n => ((polyXPlusXInv ^ n * 1).coeff 0 : ZMod 2)) ∧
      ({n : ℕ | (2 : ℤ) ∣ (polyXPlusXInv ^ n * 1).coeff 0} : Set ℕ).HasDensity 1 := by
  have hQ : ∃ n, ¬ (2 : ℤ) ∣ (polyXPlusXInv ^ n * 1).coeff 0 :=
    ⟨0, by simp [one_def]⟩
  have h := isLinearlyRecurrentSeq_constantTerm_mod_prime_iff (by decide : Nat.Prime 2)
    polyXPlusXInv 1 hQ
  have hnot : ¬ IsLinearlyRecurrentSeq (fun n => ((polyXPlusXInv ^ n * 1).coeff 0 : ZMod 2)) := by
    intro hlin
    have h1 := h.1.mp hlin 1
    rw [pow_one, coeff_zero_polyXPlusXInv] at h1
    exact h1 (dvd_zero _)
  exact ⟨hnot, h.2 hnot⟩

-- Nonzero positive test for `isLinearlyRecurrentSeq_combination_mod_prime_iff`.
example :
    IsLinearlyRecurrentSeq (fun n =>
      (fun v : Fin 2 → ZMod 3 => v 0 + 2 * v 1)
        (fun i => ((polyOnePlusX ^ (n + (![0, 1] i)) *
          (![(1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)), single 0 2] i)).coeff 0 : ZMod 3))) := by
  let F : (Fin 2 → ZMod 3) → ZMod 3 := fun v => v 0 + 2 * v 1
  let k : Fin 2 → ℕ := ![0, 1]
  let Q : Fin 2 → AddMonoidAlgebra ℤ (Fin 1 → ℤ) := ![1, single 0 2]
  have hb : ∃ n, F (fun i => ((polyOnePlusX ^ (n + k i) * Q i).coeff 0 : ZMod 3)) ≠ F 0 := by
    refine ⟨0, ?_⟩
    have h0 : (polyOnePlusX ^ (0 + k 0) * Q 0).coeff 0 = 1 := by
      simp [k, Q]
    have h1 : (polyOnePlusX ^ (0 + k 1) * Q 1).coeff 0 = 2 := by
      have hp1 : polyOnePlusX.coeff 0 = 1 := by simpa using coeff_zero_polyOnePlusX_pow 1
      simp [k, Q, hp1]
    dsimp [F]
    rw [h0, h1]
    decide
  have h := isLinearlyRecurrentSeq_combination_mod_prime_iff (by decide : Nat.Prime 3)
    polyOnePlusX F k Q hb
  exact h.1.mpr fun n => by rw [coeff_zero_polyOnePlusX_pow n]; decide

-- Nonzero positive test for `isLinearlyRecurrentSeq_constantTerm_mod_primePow_iff`.
example :
    IsLinearlyRecurrentSeq
      (fun n => ((polyOnePlusX ^ n * single 0 (4 : ℤ)).coeff 0 : ZMod (3 ^ 2))) := by
  have hQ : ∃ n, ¬ (3 : ℤ) ^ 2 ∣ (polyOnePlusX ^ n * single 0 (4 : ℤ)).coeff 0 :=
    ⟨0, by simp [one_def]⟩
  have h := isLinearlyRecurrentSeq_constantTerm_mod_primePow_iff (by decide : Nat.Prime 3)
    (by decide : 0 < 2) polyOnePlusX (single 0 4) hQ
  exact h.1.mpr fun n => by rw [coeff_zero_polyOnePlusX_pow n]; decide

-- Nonzero positive test for `isLinearlyRecurrentSeq_combination_mod_primePow_iff`.
example :
    IsLinearlyRecurrentSeq (fun n =>
      (fun v : Fin 2 → ZMod (3 ^ 2) => v 0 + v 1)
        (fun i => ((polyOnePlusX ^ (n + (![0, 1] i)) *
          (![(1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)),
            single 0 4] i)).coeff 0 : ZMod (3 ^ 2)))) := by
  let F : (Fin 2 → ZMod (3 ^ 2)) → ZMod (3 ^ 2) := fun v => v 0 + v 1
  let k : Fin 2 → ℕ := ![0, 1]
  let Q : Fin 2 → AddMonoidAlgebra ℤ (Fin 1 → ℤ) := ![1, single 0 4]
  have hb : ∃ n,
      F (fun i => ((polyOnePlusX ^ (n + k i) * Q i).coeff 0 : ZMod (3 ^ 2))) ≠ F 0 := by
    refine ⟨0, ?_⟩
    have h0 : (polyOnePlusX ^ (0 + k 0) * Q 0).coeff 0 = 1 := by
      simp [k, Q]
    have h1 : (polyOnePlusX ^ (0 + k 1) * Q 1).coeff 0 = 4 := by
      have hp1 : polyOnePlusX.coeff 0 = 1 := by simpa using coeff_zero_polyOnePlusX_pow 1
      simp [k, Q, hp1]
    dsimp [F]
    rw [h0, h1]
    decide
  have h := isLinearlyRecurrentSeq_combination_mod_primePow_iff (by decide : Nat.Prime 3)
    (by decide : 0 < 2) polyOnePlusX F k Q hb
  exact h.1.mpr fun n => by rw [coeff_zero_polyOnePlusX_pow n]; decide

-- Negative boundary test: dropping `hQ` breaks the `↔` in Theorem 16.
-- With `p = 2`, `P = x + x⁻¹` (so `2 ∣ ct[P^1]`), and `Q = 0`, the residue sequence is
-- identically zero and hence linearly recurrent, while `∀ n, ¬ (2 : ℤ) ∣ ct[P^n]` fails.
example :
    ¬ (IsLinearlyRecurrentSeq (fun n => ((polyXPlusXInv ^ n * 0).coeff 0 : ZMod 2)) ↔
        ∀ n, ¬ (2 : ℤ) ∣ (polyXPlusXInv ^ n).coeff 0) := by
  intro hiff
  have hlin : IsLinearlyRecurrentSeq (fun n => ((polyXPlusXInv ^ n * 0).coeff 0 : ZMod 2)) := by
    simpa using isLinearlyRecurrentSeq_const (0 : ZMod 2)
  have h1 := hiff.mp hlin 1
  rw [pow_one, coeff_zero_polyXPlusXInv] at h1
  exact h1 (dvd_zero _)

end MetaMathlibExt.ConstantTermLinearRepresentationCompleteTest
