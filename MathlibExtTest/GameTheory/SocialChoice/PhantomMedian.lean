/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PhantomMedian.Converse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Exact fixtures for anonymous phantom medians -/

open MathlibExt.GameTheory.FacilityLocation (median)
open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.PhantomMedian

-- The middle ballot is a genuine phantom, neither a peak nor the average of the peaks.
example : median (Fin.append (![0, 4] : Fin 2 → ℝ) (fun _ : Fin 1 => 1)) = 1 := by
  rw [amended_median_two]
  norm_num

-- Choosing the lower or upper endpoint phantom gives the min or max, without changing parity.
example : median (Fin.append (![3, 1] : Fin 2 → ℝ) (fun _ : Fin 1 => 0)) = 1 ∧
    median (Fin.append (![3, 1] : Fin 2 → ℝ) (fun _ : Fin 1 => 4)) = 3 := by
  rw [amended_median_two, amended_median_two]
  norm_num

-- Equal ballots count twice, and ballots equal to the threshold count toward its majority.
example : upperCount (![1, 3, 3, 4] : Fin 4 → ℝ) 3 = 3 := by
  simp only [upperCount, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

-- Adding two outer phantoms preserves the odd median (one new vote on each side).
example : median (Fin.append (![0, 4, 1] : Fin 3 → ℝ)
    (fun i : Fin 2 => if i = 0 then -10 else 10)) = median (![0, 4, 1] : Fin 3 → ℝ) := by
  apply median_append_outer_pair (![0, 4, 1] : Fin 3 → ℝ) (a := (0 : ℝ)) (b := 4)
    (l := -10) (u := 10) (by norm_num) (by norm_num)
  intro i
  fin_cases i <;> norm_num

private def lo : Set.Icc (0 : ℝ) 4 := ⟨0, by norm_num, by norm_num⟩
private def hi : Set.Icc (0 : ℝ) 4 := ⟨4, by norm_num, by norm_num⟩
private def mid : Set.Icc (0 : ℝ) 4 := ⟨1, by norm_num, by norm_num⟩
private def raised : Set.Icc (0 : ℝ) 4 := ⟨2, by norm_num, by norm_num⟩

private noncomputable def profile : Fin 2 → OrdinalSinglePeaked 0 4 :=
  ![symmetricReport lo, symmetricReport hi]

private noncomputable def deviating : Fin 2 → OrdinalSinglePeaked 0 4 :=
  ![symmetricReport raised, symmetricReport hi]

private noncomputable def exampleRule : OrdinalSinglePeaked.Rule (Fin 2) 0 4 :=
  rule (fun _ : Fin 1 => mid)

-- A unilateral change can move the outcome, but here it moves away from the true peak.
example : (exampleRule profile : ℝ) = 1 ∧ (exampleRule deviating : ℝ) = 2 ∧
    ¬ (profile 0).order.lt (exampleRule profile) (exampleRule deviating) := by
  refine ⟨?_, ?_, ?_⟩
  · change median (Fin.append _ (fun _ : Fin 1 => (mid : ℝ))) = 1
    rw [amended_median_two]
    change max (min (0 : ℝ) 4) (min (max 0 4) 1) = 1
    norm_num
  · change median (Fin.append _ (fun _ : Fin 1 => (mid : ℝ))) = 2
    rw [amended_median_two]
    change max (min (2 : ℝ) 4) (min (max 2 4) 1) = 2
    norm_num
  · apply rule_isStrategyProof _ profile 0 deviating
    intro i hi
    fin_cases i
    · exact (hi (by simp)).elim
    · rfl

-- The converse with one voter chooses the peak even when the domain includes different orders.
example (f : OrdinalSinglePeaked.Rule (Fin 1) 0 4)
    (hs : OrdinalSinglePeaked.Rule.IsStrategyProof f) (ho : Function.Surjective f)
    (P : Fin 1 → OrdinalSinglePeaked 0 4) : f P = (P 0).peak := by
  obtain ⟨y, rfl⟩ := one_voter_converse f hs ho
  have hp (i : Fin 1) : (P i).peak = (P 0).peak := by rw [Subsingleton.elim i 0]
  exact rule_isUnanimous y P _ hp

-- Anonymity permutes the reports, but not the fixed phantom.
example : exampleRule (profile ∘ Equiv.swap 0 1) = exampleRule profile :=
  rule_isAnonymous _ _ _

-- The two-endpoint converse must recover the interior phantom, not an endpoint.
example : ∃ y : Fin 1 → Set.Icc (0 : ℝ) 4, y 0 = mid ∧ exampleRule profile = rule y profile := by
  obtain ⟨y, hy⟩ := two_voter_endpoint_converse (by norm_num) exampleRule
    (rule_isStrategyProof _) (rule_surjective _) (rule_isAnonymous _)
  have hm : exampleRule profile = rule y profile := by
    apply hy
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨y, ?_, hm⟩
  apply Subtype.ext
  have h := congrArg Subtype.val hm
  change median (Fin.append _ (fun _ : Fin 1 => (mid : ℝ))) =
    median (Fin.append _ (fun i : Fin 1 => (y i : ℝ))) at h
  have hy' : (fun i : Fin 1 => (y i : ℝ)) = fun _ => (y 0 : ℝ) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hy', amended_median_two, amended_median_two] at h
  change max (min (0 : ℝ) 4) (min (max 0 4) 1) =
    max (min (0 : ℝ) 4) (min (max 0 4) (y 0 : ℝ)) at h
  norm_num [min_eq_right (y 0).2.2, max_eq_right (y 0).2.1] at h
  exact h.symm
