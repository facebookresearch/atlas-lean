/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import MathlibExt.NumberTheory.ChurchBicknellFibonacciConvolution
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases

/-!
# Propagation principle for base phi expansions

We bound an integer-valued sum obtained by using conjugate powers at nonnegative positions.
The tails outside positions `3` through `-4` give strict bounds on the central digits.
A finite case analysis matches each possible central block with an expansion of a number
from `0` through `17`, proving `basePhi_propagation_principle`.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Lemma 2 (a).
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

open BasePhiRepresentations (pow_add_prev bergman_value_lt)

private noncomputable def windowResidual (i : ℤ) : ℝ :=
  if i < 0 then φ ^ i else -ψ ^ i

private theorem windowResidual_integer (N : ℕ) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) : ∃ z : ℤ, ∑ i ∈ S, windowResidual i = z := by
  classical
  let P := S.filter (0 ≤ ·)
  refine ⟨(N : ℤ) - ∑ i ∈ P, (lucasNumber i.toNat : ℤ), ?_⟩
  have heq : ∑ i ∈ S, (φ ^ i - windowResidual i) = ∑ i ∈ P, (lucasNumber i.toNat : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ i
    · have hb := cb_lucas_binet i.toNat
      rw [← zpow_natCast φ, ← zpow_natCast ψ, Int.toNat_of_nonneg hi] at hb
      simpa [windowResidual, not_lt.mpr hi, hi, sub_neg_eq_add] using hb
    · simp [windowResidual, lt_of_not_ge hi, hi]
  rw [Finset.sum_sub_distrib, ← basePhiValue_eq_sum, hS.2] at heq
  push_cast
  linarith

private theorem parity_tail (Q : Finset ℤ) (a : ℤ)
    (ha : ∀ i ∈ Q, a ≤ i) (hp : ∀ i ∈ Q, Even (i - a)) :
    ∑ i ∈ Q, φ ^ (-i) < φ ^ (1 - a) := by
  have hb : IsBergmanExpansion (Q.image (- ·)) := by
    intro i hi hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hj
    obtain ⟨u, hu⟩ := hp x hx
    obtain ⟨v, hv⟩ := hp y hy
    omega
  have h := bergman_value_lt hb (k := 1 - a) (by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have := ha x hx
    omega)
  simpa only [basePhiValue, Finset.sum_image (fun x _ y _ h => neg_injective h)] using h

private theorem windowResidual_even (i : ℤ) (hi : 0 ≤ i) (he : Even i) :
    windowResidual i = -φ ^ (-i) := by
  rw [windowResidual, ite_eq_right (not_lt.mpr hi)]
  congr 1
  rw [← neg_neg ψ, ← Real.inv_goldenRatio, he.neg_zpow, inv_zpow, ← zpow_neg]

private theorem windowResidual_odd (i : ℤ) (hi : 0 ≤ i) (he : Odd i) :
    windowResidual i = φ ^ (-i) := by
  rw [windowResidual, ite_eq_right (not_lt.mpr hi)]
  rw [← neg_neg ψ, ← Real.inv_goldenRatio, he.neg_zpow, neg_neg, inv_zpow, ← zpow_neg]

private theorem powers :
    φ ^ (-1 : ℤ) = φ - 1 ∧ φ ^ (-2 : ℤ) = 2 - φ ∧
    φ ^ (-3 : ℤ) = 2 * φ - 3 ∧ φ ^ (-4 : ℤ) = 5 - 3 * φ ∧
    φ ^ (-5 : ℤ) = 5 * φ - 8 ∧ φ ^ (-6 : ℤ) = 13 - 8 * φ ∧
    φ ^ (2 : ℤ) = φ + 1 ∧ φ ^ (3 : ℤ) = 2 * φ + 1 ∧
    φ ^ (4 : ℤ) = 3 * φ + 2 ∧ φ ^ (5 : ℤ) = 5 * φ + 3 := by
  have h₁ : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have h₂ := pow_add_prev (-1)
  have h₃ := pow_add_prev (-2)
  have h₄ := pow_add_prev (-3)
  have h₅ := pow_add_prev (-4)
  have h₆ := pow_add_prev (-5)
  have h₇ := pow_add_prev 1
  have h₈ := pow_add_prev 2
  have h₉ := pow_add_prev 3
  have h₁₀ := pow_add_prev 4
  simp only [Int.reduceSub, Int.reduceAdd, zpow_zero, zpow_one] at h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h₁, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem upper_tail (S : Finset ℤ) (hS : IsBergmanExpansion S) :
    -(if (3 : ℤ) ∈ S then φ ^ (-5 : ℤ) else φ ^ (-3 : ℤ)) <
      ∑ i ∈ S.filter (3 < ·), windowResidual i ∧
    ∑ i ∈ S.filter (3 < ·), windowResidual i < φ ^ (-4 : ℤ) := by
  classical
  let E := S.filter (fun i => 3 < i ∧ Even i)
  let O := S.filter (fun i => 3 < i ∧ ¬Even i)
  have hsplit : ∑ i ∈ S.filter (3 < ·), windowResidual i =
      -(∑ i ∈ E, φ ^ (-i)) + ∑ i ∈ O, φ ^ (-i) := by
    have h := Finset.sum_filter_add_sum_filter_not (S.filter (3 < ·)) Even windowResidual
    have he : (S.filter (3 < ·)).filter Even = E := by ext; simp [E, and_assoc]
    have ho : (S.filter (3 < ·)).filter (fun i => ¬Even i) = O := by
      ext; simp [O, and_assoc]
    rw [he, ho] at h
    rw [← h, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_, hi, hp⟩ := Finset.mem_filter.mp hi
      exact windowResidual_even i (by omega) hp
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_, hi, hp⟩ := Finset.mem_filter.mp hi
      exact windowResidual_odd i (by omega) (Int.not_even_iff_odd.mp hp)
  have hE0 : 0 ≤ ∑ i ∈ E, φ ^ (-i) :=
    Finset.sum_nonneg (fun _ _ => (zpow_pos Real.goldenRatio_pos _).le)
  have hO0 : 0 ≤ ∑ i ∈ O, φ ^ (-i) :=
    Finset.sum_nonneg (fun _ _ => (zpow_pos Real.goldenRatio_pos _).le)
  have hO : ∑ i ∈ O, φ ^ (-i) < φ ^ (-4 : ℤ) := by
    apply parity_tail O 5
    · intro i hi
      obtain ⟨_, hi, hp⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := Int.not_even_iff_odd.mp hp
      omega
    · intro i hi
      obtain ⟨_, _, hp⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := Int.not_even_iff_odd.mp hp
      exact ⟨j - 2, by omega⟩
  have hE : ∑ i ∈ E, φ ^ (-i) <
      if (3 : ℤ) ∈ S then φ ^ (-5 : ℤ) else φ ^ (-3 : ℤ) := by
    by_cases h3 : (3 : ℤ) ∈ S
    · simp only [h3, ↓reduceIte]
      apply parity_tail E 6
      · intro i hi
        obtain ⟨hiS, hi, hp⟩ := Finset.mem_filter.mp hi
        have h4 : (4 : ℤ) ∉ S := by simpa using hS 3 h3
        have hn : i ≠ 4 := fun he => h4 (he ▸ hiS)
        obtain ⟨j, hj⟩ := hp
        omega
      · intro i hi
        obtain ⟨_, _, j, hj⟩ := Finset.mem_filter.mp hi
        exact ⟨j - 3, by omega⟩
    · simp only [h3, ↓reduceIte]
      apply parity_tail E 4
      · intro i hi
        have := (Finset.mem_filter.mp hi).2.1
        omega
      · intro i hi
        obtain ⟨_, _, j, hj⟩ := Finset.mem_filter.mp hi
        exact ⟨j - 2, by omega⟩
  constructor <;> linarith

private theorem lower_tail (S : Finset ℤ) (hS : IsBergmanExpansion S) :
    0 ≤ basePhiValue (S.filter (· < -4)) ∧
    basePhiValue (S.filter (· < -4)) <
      if (-4 : ℤ) ∈ S then φ ^ (-5 : ℤ) else φ ^ (-4 : ℤ) := by
  have hb : IsBergmanExpansion (S.filter (· < -4)) :=
    fun i hi hj => hS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  refine ⟨Finset.sum_nonneg (fun _ _ => (zpow_pos Real.goldenRatio_pos _).le), ?_⟩
  by_cases hm : (-4 : ℤ) ∈ S
  · simp only [hm, ↓reduceIte]
    apply bergman_value_lt hb
    intro i hi
    obtain ⟨hiS, hi⟩ := Finset.mem_filter.mp hi
    have hn : i + 1 ≠ -4 := fun he => hS i hiS (he.symm ▸ hm)
    omega
  · simp only [hm, ↓reduceIte]
    exact bergman_value_lt hb (fun i hi => (Finset.mem_filter.mp hi).2)

private noncomputable def windowSum (S : Finset ℤ) : ℝ :=
  (if (3 : ℤ) ∈ S then 2 * φ - 3 else 0) +
  (if (2 : ℤ) ∈ S then φ - 2 else 0) +
  (if (1 : ℤ) ∈ S then φ - 1 else 0) +
  (if (0 : ℤ) ∈ S then -1 else 0) +
  (if (-1 : ℤ) ∈ S then φ - 1 else 0) +
  (if (-2 : ℤ) ∈ S then 2 - φ else 0) +
  (if (-3 : ℤ) ∈ S then 2 * φ - 3 else 0) +
  (if (-4 : ℤ) ∈ S then 5 - 3 * φ else 0)

private theorem residual_split (S : Finset ℤ) :
    ∑ i ∈ S, windowResidual i = windowSum S + basePhiValue (S.filter (· < -4)) +
      ∑ i ∈ S.filter (3 < ·), windowResidual i := by
  classical
  have hsum : ∑ i ∈ S, windowResidual i =
      (∑ i ∈ S.filter (fun i => -4 ≤ i ∧ i ≤ 3), windowResidual i) +
      basePhiValue (S.filter (· < -4)) +
      ∑ i ∈ S.filter (3 < ·), windowResidual i := by
    simp only [basePhiValue, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hlo : i < -4
    · simp [hlo, windowResidual, show i < 0 by omega, show ¬(-4 ≤ i ∧ i ≤ 3) by omega,
        show ¬3 < i by omega]
    · by_cases hhi : 3 < i
      · simp [hlo, hhi, show ¬(-4 ≤ i ∧ i ≤ 3) by omega]
      · simp [hlo, hhi, show -4 ≤ i ∧ i ≤ 3 by omega]
  have hC : S.filter (fun i => -4 ≤ i ∧ i ≤ 3) = (Finset.Icc (-4) 3).filter (· ∈ S) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hI : Finset.Icc (-4 : ℤ) 3 = {-4, -3, -2, -1, 0, 1, 2, 3} := by decide
  have hp := powers
  have he2 := windowResidual_even 2 (by decide) (by decide)
  have he0 := windowResidual_even 0 (by decide) (by decide)
  have ho3 := windowResidual_odd 3 (by decide) (by decide)
  have ho1 := windowResidual_odd 1 (by decide) (by decide)
  rw [hsum, hC, Finset.sum_filter, hI]
  have hr3 : windowResidual 3 = 2 * φ - 3 := ho3.trans hp.2.2.1
  have hr2 : windowResidual 2 = φ - 2 := by rw [he2, hp.2.1]; ring
  have hr1 : windowResidual 1 = φ - 1 := ho1.trans hp.1
  have hr0 : windowResidual 0 = -1 := by simpa using he0
  have hrm1 : windowResidual (-1) = φ - 1 := by simp [windowResidual, hp.1]
  have hrm2 : windowResidual (-2) = 2 - φ := by simp [windowResidual, hp.2.1]
  have hrm3 : windowResidual (-3) = 2 * φ - 3 := by simp [windowResidual, hp.2.2.1]
  have hrm4 : windowResidual (-4) = 5 - 3 * φ := by simp [windowResidual, hp.2.2.2.1]
  rw [Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]
  simp only [hr3, hr2, hr1, hr0, hrm1, hrm2, hrm3, hrm4, windowSum]
  ring

private theorem window_bounds (N : ℕ) (S : Finset ℤ) (hS : IsBasePhiExpansion N S) :
    ∃ z : ℤ, windowSum S - (if (3 : ℤ) ∈ S then 5 * φ - 8 else 2 * φ - 3) < z ∧
      (z : ℝ) < windowSum S + (5 - 3 * φ) +
        (if (-4 : ℤ) ∈ S then 5 * φ - 8 else 5 - 3 * φ) := by
  obtain ⟨z, hz⟩ := windowResidual_integer N S hS
  obtain ⟨hlo, hhi⟩ := upper_tail S hS.1
  obtain ⟨hl0, hl⟩ := lower_tail S hS.1
  rw [residual_split] at hz
  have hp := powers
  rw [hp.2.2.1, hp.2.2.2.2.1] at hlo
  rw [hp.2.2.2.1] at hhi
  rw [hp.2.2.2.1, hp.2.2.2.2.1] at hl
  exact ⟨z, by linarith, by linarith⟩

private def smallSupport : ℕ → Finset ℤ
  | 0 => ∅
  | 1 => {0}
  | 2 => {1, -2}
  | 3 => {2, -2}
  | 4 => {2, 0, -2}
  | 5 => {3, -1, -4}
  | 6 => {3, 1, -4}
  | 7 => {4, -4}
  | 8 => {4, 0, -4}
  | 9 => {4, 1, -2, -4}
  | 10 => {4, 2, -2, -4}
  | 11 => {4, 2, 0, -2, -4}
  | 12 => {5, -1, -3, -6}
  | 13 => {5, 1, -3, -6}
  | 14 => {5, 2, -3, -6}
  | 15 => {5, 2, 0, -3, -6}
  | 16 => {5, 3, -1, -6}
  | 17 => {5, 3, 1, -6}
  | _ => ∅

private theorem small_expansion (n : ℕ) (hn : n ≤ 17) :
    IsBasePhiExpansion n (smallSupport n) := by
  obtain ⟨h₁, h₂, h₃, h₄, _h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := powers
  interval_cases n <;> refine ⟨by rw [isBergmanExpansion_iff]; decide, ?_⟩
  all_goals simp [basePhiValue, smallSupport, h₁, h₂, h₃, h₄, h₆, h₇, h₈, h₉, h₁₀]
  all_goals ring

private theorem block_same (S T : Finset ℤ) (w : List ℕ) (k : ℤ)
    (h : ∀ j : ℕ, j < w.length → (k - j ∈ S ↔ k - j ∈ T)) :
    HasDigitBlock S k w ↔ HasDigitBlock T k w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [HasDigitBlock]
    have h0 : (k ∈ S ↔ k ∈ T) := by simpa using h 0 (by simp)
    have ht := ih (k - 1) (by
      intro j hj
      have h' := h (j + 1) (by simpa using Nat.succ_lt_succ hj)
      rw [show k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact h')
    exact and_congr (iff_congr h0 Iff.rfl) ht

private theorem window_reduction_of_three_mem (N : ℕ) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) (h3 : (3 : ℤ) ∈ S) :
    ∃ m ≤ 17, ∀ i : ℤ, -4 ≤ i → i ≤ 3 → (i ∈ S ↔ i ∈ smallSupport m) := by
  classical
  obtain ⟨z, hlo, hhi⟩ := window_bounds N S hS
  have hφlo : (8 / 5 : ℝ) < φ := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hφhi : φ < (13 / 8 : ℝ) := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  by_cases h2 : (2 : ℤ) ∈ S
  · exact False.elim (hS.1 2 h2 (by simpa using h3))
  · by_cases h1 : (1 : ℤ) ∈ S
    · by_cases h0 : (0 : ℤ) ∈ S
      · exact False.elim (hS.1 0 h0 (by simpa using h1))
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · exact False.elim (hS.1 (-2) hm2 (by simpa using hm1))
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨6, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨17, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
    · by_cases h0 : (0 : ℤ) ∈ S
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · exact False.elim (hS.1 (-1) hm1 (by simpa using h0))
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · exact False.elim (hS.1 (-2) hm2 (by simpa using hm1))
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨5, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨16, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega

private theorem window_reduction_of_three_not_mem (N : ℕ) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) (h3 : (3 : ℤ) ∉ S) :
    ∃ m ≤ 17, ∀ i : ℤ, -4 ≤ i → i ≤ 3 → (i ∈ S ↔ i ∈ smallSupport m) := by
  classical
  obtain ⟨z, hlo, hhi⟩ := window_bounds N S hS
  have hφlo : (8 / 5 : ℝ) < φ := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hφhi : φ < (13 / 8 : ℝ) := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  by_cases h2 : (2 : ℤ) ∈ S
  · by_cases h1 : (1 : ℤ) ∈ S
    · exact False.elim (hS.1 1 h1 (by simpa using h2))
    · by_cases h0 : (0 : ℤ) ∈ S
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · exact False.elim (hS.1 (-1) hm1 (by simpa using h0))
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨11, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨4, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · refine ⟨15, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-2 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < -1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-2 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < -1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-2 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < -1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-2 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < -1 := by exact_mod_cast hzhi
                omega
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · exact False.elim (hS.1 (-2) hm2 (by simpa using hm1))
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨10, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨3, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · refine ⟨14, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
  · by_cases h1 : (1 : ℤ) ∈ S
    · by_cases h0 : (0 : ℤ) ∈ S
      · exact False.elim (hS.1 0 h0 (by simpa using h1))
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · exact False.elim (hS.1 (-2) hm2 (by simpa using hm1))
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 2 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 2 := by exact_mod_cast hzhi
                omega
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨9, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨2, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · refine ⟨13, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
    · by_cases h0 : (0 : ℤ) ∈ S
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · exact False.elim (hS.1 (-1) hm1 (by simpa using h0))
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (-1 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 0 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 0 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨8, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨1, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;>
                  simp_all only [smallSupport, Finset.mem_singleton, Int.reduceEq]
      · by_cases hm1 : (-1 : ℤ) ∈ S
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · exact False.elim (hS.1 (-2) hm2 (by simpa using hm1))
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · refine ⟨12, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
        · by_cases hm2 : (-2 : ℤ) ∈ S
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · exact False.elim (hS.1 (-3) hm3 (by simpa using hm2))
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
          · by_cases hm3 : (-3 : ℤ) ∈ S
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · exact False.elim (hS.1 (-4) hm4 (by simpa using hm3))
              · simp only [windowSum, h3, h2, h1, h0, hm1, hm2, hm3, hm4, ↓reduceIte] at hlo hhi
                have hzlo : (0 : ℝ) < z := by linarith only [hlo, hφlo, hφhi]
                have hzhi : (z : ℝ) < 1 := by linarith only [hhi, hφlo, hφhi]
                have hzlo' : (0 : ℤ) < z := by exact_mod_cast hzlo
                have hzhi' : z < 1 := by exact_mod_cast hzhi
                omega
            · by_cases hm4 : (-4 : ℤ) ∈ S
              · refine ⟨7, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.mem_insert,
                  Finset.mem_singleton, Int.reduceEq, false_or, or_false]
              · refine ⟨0, by decide, ?_⟩
                intro i hi hi'
                interval_cases i <;> simp_all only [smallSupport, Finset.notMem_empty]

private theorem window_reduction (N : ℕ) (S : Finset ℤ) (hS : IsBasePhiExpansion N S) :
    ∃ m ≤ 17, ∀ i : ℤ, -4 ≤ i → i ≤ 3 → (i ∈ S ↔ i ∈ smallSupport m) := by
  by_cases h3 : (3 : ℤ) ∈ S
  · exact window_reduction_of_three_mem N S hS h3
  · exact window_reduction_of_three_not_mem N S hS h3

/-- **Propagation principle for base phi expansions.** Let $w = w_1 \cdots w_8$ be a word of
length $8$ over the natural numbers. Say that a base phi expansion $S$ (the set of positions of its
digits $1$) contains $w$ centrally if for each $j = 1, \dots, 8$ the position $4 - j$ lies in $S$
exactly when $w_j = 1$, that is, if its digits $d_3 d_2 d_1 d_0 \cdot d_{-1} d_{-2} d_{-3} d_{-4}$
spell $w$. If no base phi expansion of any natural number $N \le 17$ contains $w$ centrally, then
no base phi expansion of any natural number contains $w$ centrally.

The hypothesis includes $N = 0$, as in the paper's proof.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 2 (a) (`integers-2024-A24-lem-2`). -/
public theorem basePhi_propagation_principle (w : List ℕ) (hw : w.length = 8)
    (h : ∀ N ≤ 17, ∀ S, IsBasePhiExpansion N S → ¬ HasDigitBlock S 3 w) (N : ℕ)
    (S : Finset ℤ) (hS : IsBasePhiExpansion N S) : ¬ HasDigitBlock S 3 w
    := by
  intro hblock
  obtain ⟨m, hm, hsame⟩ := window_reduction N S hS
  apply h m hm (smallSupport m) (small_expansion m hm)
  apply (block_same S (smallSupport m) w 3 (by
    intro j hj
    apply hsame (3 - j) <;> omega)).mp hblock

end

end MetaMathlibExt
