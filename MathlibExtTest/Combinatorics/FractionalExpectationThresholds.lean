/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.FractionalExpectationThresholds

open Set unitInterval
open MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted.FractionalExpectationThresholds

namespace MathlibExtTest.Combinatorics.FractionalExpectationThresholds

-- The supremum is taken in the closed unit interval, but only interior parameters are tested.
example {X : Type*} [Fintype X] : q_c (∅ : Set (Set X)) = 1 := by
  classical
  unfold q_c
  convert csSup_Ioo (zero_lt_one : (0 : I) < 1) using 2
  ext p
  constructor
  · exact fun h => h.1
  · exact fun hp => ⟨hp, ∅, by simp, by simp⟩

-- Covering an empty member forces a cost-one witness at every parameter.
example {X : Type*} [Fintype X] {F : Set (Set X)} (h : ∅ ∈ F) : q_c F = 0 := by
  classical
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro p ⟨_, G, hc, hb⟩
  obtain ⟨S, hS, hsub⟩ := hc ∅ h
  have he : S = ∅ := Set.subset_empty_iff.mp hsub
  subst S
  have hle := Finset.single_le_sum (f := fun S : Set X => (p : ℝ) ^ S.ncard)
    (fun S _ => pow_nonneg p.2.1 S.ncard) hS
  simp only [Set.ncard_empty, pow_zero] at hle
  linarith

-- At the smallest allowed rank the conversion of logarithms is an equality.
example : K * Real.log 2 = 6 * Real.logb 2 4 := by
  have h : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [K, Real.logb, h]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  ring

-- Require both points of a two-point ground set. The only minimal member has size two.
private abbrev both : Set (Set Bool) := {univ}

private theorem rank_both : l both = 2 := by
  classical
  let A : both := ⟨univ, rfl⟩
  have hm : IsMin A := fun B _ => by
    change (univ : Set Bool) ⊆ B.val
    rw [show B.val = univ from B.property]
  have hcard : A.val.ncard = 2 := by simp [A]
  apply le_antisymm
  · exact ciSup_le' fun B => ciSup_le' fun _ => by
      rw [show B.val = univ from B.property]; exact hcard.le
  · rw [← hcard]
    exact le_ciSup_of_le (Set.finite_range _).bddAbove A <|
      le_ciSup_of_le (Set.finite_range _).bddAbove hm le_rfl

-- The one-set cover costs (1/2)^2. It gives a concrete fractional bound, with no use of
-- an assumed threshold theorem: even the trivial upper bound p_c ≤ 1 suffices here.
example : (p_c both : ℝ) ≤ K * q_f both * Real.log (l both) := by
  classical
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc : p ≤ q_c both := by
    apply le_sSup
    refine ⟨⟨?_, ?_⟩, {univ}, ?_, ?_⟩
    · change (0 : ℝ) < 1 / 2; norm_num
    · change (1 / 2 : ℝ) < 1; norm_num
    · rintro T (rfl : T = univ)
      exact ⟨univ, by simp, Subset.rfl⟩
    · norm_num [p, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hf : (1 / 2 : ℝ) ≤ q_f both := hc.trans (q_c_le_q_f both)
  rw [rank_both, Nat.cast_ofNat, K]
  calc
    _ ≤ 1 := (p_c both).2.2
    _ ≤ 12 * (q_f both : ℝ) := by linarith
    _ = _ := by field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

-- The theorem at the universe of `Fin n`, with the constant `K`, which is positive.
example (n : ℕ) (𝓕 : Set (Set (Fin n))) (h𝓕 : IsUpperSet 𝓕) (hl : 2 ≤ l 𝓕) :
    (p_c 𝓕 : ℝ) ≤ K * q_f 𝓕 * Real.log (l 𝓕) ∧ 0 < K :=
  ⟨p_c_le_K_mul_q_f_mul_log 𝓕 h𝓕 hl, by unfold K; positivity⟩

-- The existential statement holds for families on types in `Type`.
example : ∃ C : ℝ, ∀ (X : Type) [Fintype X] (𝓕 : Set (Set X)),
    IsUpperSet 𝓕 → 2 ≤ l 𝓕 → (p_c 𝓕 : ℝ) ≤ C * q_f 𝓕 * Real.log (l 𝓕) :=
  theorem_1_1

-- The explicit bound at the family `both`, whose hypotheses hold: it is an upper set of rank two.
example : (p_c both : ℝ) ≤ K * q_f both * Real.log (l both) :=
  p_c_le_K_mul_q_f_mul_log both (fun A B hAB hA => by
    rw [show A = univ from hA] at hAB
    exact (show B = univ from univ_subset_iff.mp hAB)) (by rw [rank_both])

end MathlibExtTest.Combinatorics.FractionalExpectationThresholds
