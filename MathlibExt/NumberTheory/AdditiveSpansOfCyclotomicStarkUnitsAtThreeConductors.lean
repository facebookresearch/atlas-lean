/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Additive conjugate spans of real cyclotomic Stark units
-/
namespace CyclotomicStarkSpans
open Matrix Finset
private def phi {K : Type*} [CommRing K] (x : K) : K :=
  x ^ 8 - x ^ 7 + x ^ 5 - x ^ 4 + x ^ 3 - x + 1

private lemma root {K : Type*} [Field K] (x : K) (h : x ^ 15 = 1) (h3 : x ^ 3 ≠ 1)
    (h5 : x ^ 5 ≠ 1) : phi x = 0 := by
  have e : phi x * (x ^ 3 - 1) * (x ^ 5 - 1) = 0 := by
    unfold phi
    linear_combination (x - 1) * (h)
  exact
    (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h5))).resolve_right
      (sub_ne_zero.mpr h3)

private def traceBasis {K : Type*} [CommRing K] (z : K) (n i : ℕ) : K :=
  if i = 0 then 1 else z ^ i + z ^ (n - i)

private def unitVal {K : Type*} [CommRing K] (z : K) (n a : ℕ) : K :=
  (1 - z ^ a) * (1 - z ^ (n - a))

private lemma expand {K : Type*} [CommRing K] (z : K) (n a : ℕ) (ha : a ≤ n)
    (h : z ^ n = 1) : unitVal z n a = 2 - z ^ a - z ^ (n - a) := by
  have eq : z ^ a * z ^ (n - a) = 1 := by rw [← pow_add, Nat.add_sub_of_le ha, h]
  unfold unitVal; linear_combination eq

private def sTr {K : Type*} [CommRing K] (t : K) : ℕ → K
  | 0 => 2
  | 1 => t
  | n + 2 => t * sTr t (n + 1) - sTr t n

private lemma trEval {K : Type*} [Field K] (z : K) (h : z ≠ 0) (n : ℕ) :
    sTr (z + z⁻¹) n = z ^ n + z⁻¹ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sTr]; ring
  | one => simp [sTr]
  | more n h₀ h₁ =>
    rw [sTr, h₀, h₁]; have hp := mul_inv_cancel₀ h
    linear_combination (z ^ n + z⁻¹ ^ n) * hp

private lemma trTwo (n : ℕ) : sTr (2 : ℤ) n = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h h' => rw [sTr, h, h']; norm_num

private def statement (r : ℕ) (D : Fin (4 * r) → ℤ) : Prop :=
  let h := 4 * r
  let n := 15 * r
  ∃ A L R Li Ri : Matrix (Fin h) (Fin h) ℤ,
    ∃ a : Fin h → ℕ,
      (∀ i, a i > 0 ∧ 2 * a i < n ∧ (a i).Coprime n) ∧
        (∀ k : Fin n, k.val > 0 → 2 * k.val < n → k.val.Coprime n → ∃! i, a i = k.val) ∧
          L * Li = 1 ∧
            Li * L = 1 ∧
              R * Ri = 1 ∧
                Ri * R = 1 ∧
                  L * A * R = diagonal D ∧
                    ∀ z : ℂ,
                      z ^ n = 1 →
                        z ^ (3 * r) ≠ 1 →
                          z ^ (5 * r) ≠ 1 →
                            (sTr (z + z⁻¹) (4 * r) - sTr (z + z⁻¹) (3 * r) +
                                    sTr (z + z⁻¹) r -
                                  1 =
                                0) ∧
                              ∀ j,
                                unitVal z n (a j) =
                                  ∑ i : Fin h, (A i j : ℂ) * traceBasis z n i.val

private def A15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, 2, 1, 2], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![0, 0, -1, 1]]

private def L15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1], ![1, 2, 2, 3]]

private def R15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]

private def Li15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, 2, 3, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0]]

private def Ri15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]

private def B15 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 7]]

private def a15 : Fin 4 → ℕ :=
  ![1, 2, 4, 7]

private def diag15 : Fin 4 → ℤ :=
  ![1, 1, 1, 7]

private lemma coeff15 (z : ℂ) (hz : z ^ 15 = 1) (h : phi (z ^ 1) = 0) (j : Fin 4) :
    unitVal z 15 (a15 j) = ∑ i : Fin 4, (A15 i j : ℂ) * traceBasis z 15 i.val := by
  rw [expand z _ _ ((by decide +kernel : ∀ j : Fin 4, a15 j ≤ 15) j) hz]; fin_cases j
  · norm_num [a15, A15, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a15, A15, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a15, A15, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 6 - z ^ 5 + 1) * h
  · norm_num [a15, A15, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 5 - 2 * z ^ 4 - 2 * z ^ 3 - z ^ 2) * h

private lemma block15 : statement 1 diag15 := by
  refine ⟨A15, L15, R15, Li15, Ri15, a15, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk h2 hc
    have e :=
      (by decide +kernel :
          ∀ k : Fin 15,
            k.val > 0 → 2 * k.val < 15 → k.val.Coprime 15 → ∃ i : Fin 4, a15 i = k.val)
        k hk h2 hc
    obtain ⟨i, hi⟩ := e
    exact
      ⟨i, hi, fun j hj =>
        (by decide +kernel : ∀ j i : Fin 4, a15 j = a15 i → j = i) j i (hj.trans hi.symm)⟩
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 4, ∑ k : Fin 4, L15 i k * Li15 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 4, ∑ k : Fin 4, Li15 i k * L15 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 4, ∑ k : Fin 4, R15 i k * Ri15 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 4, ∑ k : Fin 4, Ri15 i k * R15 k j = if i = j then 1 else 0)
        i j
  · have p (i : Fin 4) : ∀ j : Fin 4, (∑ k : Fin 4, L15 i k * A15 k j) = B15 i j := by
      fin_cases i <;> decide +kernel
    have e : L15 * A15 = B15 := Matrix.ext p
    rw [e]; ext i j
    change (∑ k : Fin 4, B15 i k * R15 k j) = (if i = j then diag15 i else 0)
    exact
      (by decide +kernel :
          ∀ i j : Fin 4,
            (∑ k : Fin 4, B15 i k * R15 k j) = (if i = j then diag15 i else 0))
        i j
  · intro z hz h3 h5
    have h : phi (z ^ 1) = 0 :=
      root _ (by simpa only [← pow_mul] using hz) (by simpa only [← pow_mul] using h3)
        (by simpa only [← pow_mul] using h5)
    refine ⟨?_, coeff15 z hz h⟩; have hn : z ≠ 0 := by intro e; subst z; norm_num at hz
    simp only [trEval z hn, inv_pow]; unfold phi at h; field_simp
    linear_combination (norm := ring_nf) h * z ^ (4)

private def A45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![-1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0],
    ![0, -1, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, -1, 1, 0, 0, 1],
    ![0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0], ![0, 0, 0, 0, 0, -1, 1, -1, 1, -1, 1, 0]]

private def L45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 2, 2, 0, 2, -2, 0, 2, 2, 0, 4, 2], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def R45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1, 0, 0, 0, 0, 0, -1, 0, 1, -1, -1, -1], ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def Li45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![2, 2, 2, 2, 2, 2, 4, 2, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]]

private def Ri45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0], ![0, 1, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, -1, 0, 0, 1, -1, 0], ![0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, -1], ![0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def B45 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0], ![0, 1, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, -1, 0, 0, 1, -1, 0], ![0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, -1], ![0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def a45 : Fin 12 → ℕ :=
  ![1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22]

private def diag45 : Fin 12 → ℤ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0]

private lemma coeff45 (z : ℂ) (hz : z ^ 45 = 1) (h : phi (z ^ 3) = 0) (j : Fin 12) :
    unitVal z 45 (a45 j) = ∑ i : Fin 12, (A45 i j : ℂ) * traceBasis z 45 i.val := by
  rw [expand z _ _ ((by decide +kernel : ∀ j : Fin 12, a45 j ≤ 45) j) hz]; fin_cases j
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (z ^ 20 - z ^ 19 - z ^ 16 - z ^ 5 - z ^ 2 + z) * h
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 20 + z ^ 19 - z ^ 17 - z ^ 4 + z ^ 2 - z) * h
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 19 - z ^ 14 - z ^ 7 - z ^ 2) * h
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 20 - z ^ 13 - z ^ 8 - z) * h
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 17 - z ^ 14 - z ^ 11 - z ^ 10 - z ^ 7 - z ^ 4) * h
  · norm_num [a45, A45, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 14 - z ^ 13 - z ^ 11 - z ^ 10 - z ^ 8 - z ^ 7) * h

private lemma block45 : statement 3 diag45 := by
  refine ⟨A45, L45, R45, Li45, Ri45, a45, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk h2 hc
    have e :=
      (by decide +kernel :
          ∀ k : Fin 45,
            k.val > 0 → 2 * k.val < 45 → k.val.Coprime 45 → ∃ i : Fin 12, a45 i = k.val)
        k hk h2 hc
    obtain ⟨i, hi⟩ := e
    exact
      ⟨i, hi, fun j hj =>
        (by decide +kernel : ∀ j i : Fin 12, a45 j = a45 i → j = i) j i
          (hj.trans hi.symm)⟩
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 12, ∑ k : Fin 12, L45 i k * Li45 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 12, ∑ k : Fin 12, Li45 i k * L45 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 12, ∑ k : Fin 12, R45 i k * Ri45 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 12, ∑ k : Fin 12, Ri45 i k * R45 k j = if i = j then 1 else 0)
        i j
  · have p (i : Fin 12) : ∀ j : Fin 12, (∑ k : Fin 12, L45 i k * A45 k j) = B45 i j := by
      fin_cases i <;> decide +kernel
    have e : L45 * A45 = B45 := Matrix.ext p
    rw [e]; ext i j
    change (∑ k : Fin 12, B45 i k * R45 k j) = (if i = j then diag45 i else 0)
    exact
      (by decide +kernel :
          ∀ i j : Fin 12,
            (∑ k : Fin 12, B45 i k * R45 k j) = (if i = j then diag45 i else 0))
        i j
  · intro z hz h3 h5
    have h : phi (z ^ 3) = 0 :=
      root _ (by simpa only [← pow_mul] using hz) (by simpa only [← pow_mul] using h3)
        (by simpa only [← pow_mul] using h5)
    refine ⟨?_, coeff45 z hz h⟩; have hn : z ≠ 0 := by intro e; subst z; norm_num at hz
    simp only [trEval z hn, inv_pow]; unfold phi at h; field_simp
    linear_combination (norm := ring_nf) h * z ^ (12)

private def A75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, -1, 1, 0, 0, 0]]

private def L75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 2, -4, 2, 0, 6, 2, 2, 6, 0, 2, 6, 2, 2, 0, 2, 2, 6, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def R75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def Li75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, -2, 6, 6, 6, 6, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def Ri75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def B75 : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def a75 : Fin 20 → ℕ :=
  ![1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22, 23, 26, 28, 29, 31, 32, 34, 37]

private def diag75 : Fin 20 → ℤ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 10, 0, 0, 0]

private lemma coeff75 (z : ℂ) (hz : z ^ 75 = 1) (h : phi (z ^ 5) = 0) (j : Fin 20) :
    unitVal z 75 (a75 j) = ∑ i : Fin 20, (A75 i j : ℂ) * traceBasis z 75 i.val := by
  rw [expand z _ _ ((by decide +kernel : ∀ j : Fin 20, a75 j ≤ 75) j) hz]; fin_cases j
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; ring
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (z ^ 33 - z ^ 32 - z ^ 27 - z ^ 8 - z ^ 3 + z ^ 2) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 33 + z ^ 32 - z ^ 28 - z ^ 7 + z ^ 3 - z ^ 2) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 31 - z ^ 24 - z ^ 11 - z ^ 4) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 33 - z ^ 22 - z ^ 13 - z ^ 2) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 34 - z ^ 21 - z ^ 14 - z) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 29 - z ^ 24 - z ^ 19 - z ^ 16 - z ^ 11 - z ^ 6) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 28 - z ^ 23 - z ^ 18 - z ^ 17 - z ^ 12 - z ^ 7) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 26 - z ^ 21 - z ^ 19 - z ^ 16 - z ^ 14 - z ^ 9) * h
  · norm_num [a75, A75, traceBasis, Fin.sum_univ_succ]; unfold phi at h
    linear_combination (-z ^ 23 - z ^ 22 - z ^ 18 - z ^ 17 - z ^ 13 - z ^ 12) * h

private lemma block75 : statement 5 diag75 := by
  refine ⟨A75, L75, R75, Li75, Ri75, a75, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk h2 hc
    have e :=
      (by decide +kernel :
          ∀ k : Fin 75,
            k.val > 0 → 2 * k.val < 75 → k.val.Coprime 75 → ∃ i : Fin 20, a75 i = k.val)
        k hk h2 hc
    obtain ⟨i, hi⟩ := e
    exact
      ⟨i, hi, fun j hj =>
        (by decide +kernel : ∀ j i : Fin 20, a75 j = a75 i → j = i) j i
          (hj.trans hi.symm)⟩
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 20, ∑ k : Fin 20, L75 i k * Li75 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 20, ∑ k : Fin 20, Li75 i k * L75 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 20, ∑ k : Fin 20, R75 i k * Ri75 k j = if i = j then 1 else 0)
        i j
  · ext i j
    exact
      (by decide +kernel :
          ∀ i j : Fin 20, ∑ k : Fin 20, Ri75 i k * R75 k j = if i = j then 1 else 0)
        i j
  · have p (i : Fin 20) : ∀ j : Fin 20, (∑ k : Fin 20, L75 i k * A75 k j) = B75 i j := by
      fin_cases i <;> decide +kernel
    have e : L75 * A75 = B75 := Matrix.ext p
    rw [e]; ext i j
    change (∑ k : Fin 20, B75 i k * R75 k j) = (if i = j then diag75 i else 0)
    exact
      (by decide +kernel :
          ∀ i j : Fin 20,
            (∑ k : Fin 20, B75 i k * R75 k j) = (if i = j then diag75 i else 0))
        i j
  · intro z hz h3 h5
    have h : phi (z ^ 5) = 0 :=
      root _ (by simpa only [← pow_mul] using hz) (by simpa only [← pow_mul] using h3)
        (by simpa only [← pow_mul] using h5)
    refine ⟨?_, coeff75 z hz h⟩; have hn : z ≠ 0 := by intro e; subst z; norm_num at hz
    simp only [trEval z hn, inv_pow]; unfold phi at h; field_simp
    linear_combination (norm := ring_nf) h * z ^ (20)

/-- **Additive spans of cyclotomic Stark units at three conductors.**
For $f=15,45,75$ let $\zeta$ have exact order $f$, put $t=\zeta+\zeta^{-1}$,
$R_f=\mathbf Z[t]$, and let $L_f$ be the additive span of the conjugates
$u_a=(1-\zeta^a)(1-\zeta^{-a})$ for $a$ prime to $f$. Then
$$R_{15}/L_{15}\simeq\mathbf Z/7,\qquad
R_{45}/L_{45}\simeq\mathbf Z^3\oplus\mathbf Z/6,\qquad
R_{75}/L_{75}\simeq\mathbf Z^3\oplus\mathbf Z/10.$$
These are additive quotients. Although every $u_a$ is a unit, the conjugates
span a proper sublattice even at conductor fifteen, and lose three ranks at the
two nonsquarefree conductors.

Write $f=15r$. The real cyclotomic polynomial is
$S_{4r}(t)-S_{3r}(t)+S_r(t)-1$, where $S_0=2$, $S_1=t$ and
$S_{j+2}=tS_{j+1}-S_j$. It vanishes at $\zeta+\zeta^{-1}$ and equals one at
two. The standard power basis has degree $4r$; replacing its positive powers by
$S_j(t)=\zeta^j+\zeta^{-j}$ preserves the integral lattice because these are
monic of degree $j$. In this basis two integral changes of basis take the
family $2-S_a(t)$ to Smith form. The numbers of unit entries are $3,8,16$;
the next entry is $7,6,10$ respectively, and any remaining entries vanish.

Source: Samit Dasgupta and Matthew Greenberg, [The Rank One Abelian Stark Conjecture](https://swc-math.github.io/aws/2011/2011DasguptaGreenbergNotes.pdf#page=8),
§1.1, pp. 7–8, eq. (1.1). The real cyclotomic units are the source input. Their
three additive quotient groups are derived here. -/
public theorem additive_spans_of_cyclotomic_stark_units_at_three_conductors :
    ∃ S : ℂ → ℕ → ℂ,
      (∀ t, S t 0 = 2 ∧ S t 1 = t ∧ ∀ n, S t (n + 2) = t * S t (n + 1) - S t n) ∧
        (∀ z : ℂ, z ≠ 0 → ∀ n, S (z + z⁻¹) n = z ^ n + z⁻¹ ^ n) ∧
          ∀ k : Fin 3,
            let r := (![1, 3, 5] k : ℕ)
            let h := 4 * r
            let n := 15 * r
            let v := (![3, 8, 16] k : ℕ)
            let e := (![7, 6, 10] k : ℤ)
            let d (i : Fin h) : ℤ := if i.val < v then 1 else if i.val = v then e else 0
            S 2 (4 * r) - S 2 (3 * r) + S 2 r - 1 = 1 ∧
              ∃ A L R Li Ri : Matrix (Fin h) (Fin h) ℤ,
                ∃ a : Fin h → ℕ,
                  (∀ i, a i > 0 ∧ 2 * a i < n ∧ (a i).Coprime n) ∧
                    (∀ j : Fin n,
                        j.val > 0 → 2 * j.val < n → j.val.Coprime n → ∃! i, a i = j.val) ∧
                      L * Li = 1 ∧
                        Li * L = 1 ∧
                          R * Ri = 1 ∧
                            Ri * R = 1 ∧
                              L * A * R = diagonal d ∧
                                ∀ z : ℂ,
                                  z ^ n = 1 →
                                    z ^ (3 * r) ≠ 1 →
                                      z ^ (5 * r) ≠ 1 →
                                        (S (z + z⁻¹) (4 * r) - S (z + z⁻¹) (3 * r) +
                                                S (z + z⁻¹) r -
                                              1 =
                                            0) ∧
                                          ∀ j,
                                            (1 - z ^ (a j)) * (1 - z ^ (n - a j)) =
                                              ∑ i : Fin h,
                                                (A i j : ℂ) *
                                                  (if i.val = 0 then 1
                                                  else z ^ i.val + z ^ (n - i.val)) := by
  refine ⟨sTr, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, trEval, ?_⟩
  intro k r h n v e d; constructor
  · have two (j : ℕ) : sTr (2 : ℂ) j = 2 := by
      induction j using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more j h h' => rw [sTr, h, h']; norm_num
    rw [two, two, two]; norm_num
  · change statement r d
    revert d; dsimp only [r, h, v, e]; fin_cases k
    · change statement 1 (fun i => if i.val < 3 then 1 else if i.val = 3 then 7 else 0)
      have hd :
          (fun i : Fin 4 => if i.val < 3 then 1 else if i.val = 3 then 7 else 0) = diag15 := by
        funext i; fin_cases i <;> rfl
      rw [hd]; exact block15
    · change statement 3 (fun i => if i.val < 8 then 1 else if i.val = 8 then 6 else 0)
      have hd :
          (fun i : Fin 12 => if i.val < 8 then 1 else if i.val = 8 then 6 else 0) = diag45 := by
        funext i; fin_cases i <;> rfl
      rw [hd]; exact block45
    · change statement 5 (fun i => if i.val < 16 then 1 else if i.val = 16 then 10 else 0)
      have hd :
          (fun i : Fin 20 => if i.val < 16 then 1 else if i.val = 16 then 10 else 0) = diag75 := by
        funext i; fin_cases i <;> rfl
      rw [hd]; exact block75

end CyclotomicStarkSpans
