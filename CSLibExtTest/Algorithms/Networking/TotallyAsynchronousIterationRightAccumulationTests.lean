/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.TotallyAsynchronousIteration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing writes accumulating from the right

One node starts at zero. At times `tₖ = 1 + (1/2)^k` it writes `(1/2)^k`, using the update
`x ↦ min (2 * x) 1` on finite values. Computations on `[tₖ₊₁, tₖ]` account for these writes;
unit intervals from time 2 onward keep the value at 1. The trace is continuous at time 1,
yet the genuine write completions have no first element.
-/

namespace Cslib.Algorithms.Networking.AsynchronousIteration.RightAccumulationTests

open Filter Set
open scoped NNReal Topology

private noncomputable def gain (n : ℕ) : ℝ≥0 := (1 / 2) ^ n

private noncomputable def finish (n : ℕ) : ℝ≥0 := 1 + gain n

private noncomputable def amount (n : ℕ) : EReal := (gain n : ℝ)

private theorem gain_anti : StrictAnti gain :=
  pow_right_strictAnti₀ (by norm_num : 0 < (1 / 2 : ℝ≥0)) (by norm_num)

private theorem amount_anti : StrictAnti amount := fun _ _ h ↦
  EReal.coe_lt_coe_iff.mpr (NNReal.coe_lt_coe.mpr (gain_anti h))

private theorem finish_anti : StrictAnti finish := fun _ _ h ↦ add_lt_add_right (gain_anti h) 1

private theorem finish_gt_one (n : ℕ) : 1 < finish n := by
  dsimp [finish, gain]
  apply lt_add_of_pos_right
  positivity

private theorem finish_zero : finish 0 = 2 := by norm_num [finish, gain]

private theorem finish_le_two (n : ℕ) : finish n ≤ 2 :=
  (finish_anti.antitone (Nat.zero_le n)).trans_eq finish_zero

private theorem amount_nonneg (n : ℕ) : 0 ≤ amount n :=
  EReal.coe_nonneg.mpr (NNReal.coe_nonneg _)

private theorem amount_zero : amount 0 = 1 := by norm_num [amount, gain]

private theorem gain_tendsto : Tendsto gain atTop (𝓝 0) :=
  NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

private theorem finish_tendsto : Tendsto finish atTop (𝓝 1) := by
  change Tendsto (fun n ↦ 1 + gain n) atTop (𝓝 1)
  simpa only [add_zero] using gain_tendsto.const_add 1

private theorem amount_tendsto : Tendsto amount atTop (𝓝 0) := by
  change Tendsto (fun n ↦ ((gain n : ℝ) : EReal)) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (continuous_coe_real_ereal.comp NNReal.continuous_coe).continuousAt.tendsto.comp gain_tendsto

private noncomputable def level (t : ℝ≥0) : EReal := ⨆ k, if finish k ≤ t then amount k else 0

private theorem level_nonneg (t : ℝ≥0) : 0 ≤ level t := by
  apply le_trans _ (le_iSup (fun k ↦ if finish k ≤ t then amount k else 0) 0)
  split_ifs
  · exact amount_nonneg _
  · exact le_rfl

private theorem level_eq_zero {t : ℝ≥0} (ht : t ≤ 1) : level t = 0 := by
  simp [level, fun k ↦ ((ht.trans_lt (finish_gt_one k))).not_ge]

private theorem level_eq_of_first {t : ℝ≥0} {n : ℕ} (hready : finish n ≤ t)
    (hwaiting : ∀ k < n, t < finish k) : level t = amount n := by
  apply le_antisymm
  · apply iSup_le
    intro k
    split_ifs with hk
    · exact amount_anti.antitone (le_of_not_gt fun h ↦ (hwaiting k h).not_ge hk)
    · exact amount_nonneg n
  · change amount n ≤ ⨆ k, if finish k ≤ t then amount k else 0
    simpa only [ite_eq_left hready] using le_iSup (fun k ↦ if finish k ≤ t then amount k else 0) n

private theorem level_at_finish (n : ℕ) : level (finish n) = amount n :=
  level_eq_of_first le_rfl (fun _ hk ↦ finish_anti hk)

private theorem level_eq_one {t : ℝ≥0} (ht : 2 ≤ t) : level t = 1 :=
  (level_eq_of_first (finish_zero.le.trans ht) (by simp)).trans amount_zero

private theorem level_le_amount {t : ℝ≥0} {n : ℕ} (ht : t < finish n) : level t ≤ amount n := by
  apply iSup_le
  intro k
  split_ifs with hk
  · exact amount_anti.antitone (le_of_not_gt fun h ↦ (ht.trans (finish_anti h)).not_ge hk)
  · exact amount_nonneg n

private theorem level_continuousAt_one : ContinuousAt level 1 := by
  rw [ContinuousAt, level_eq_zero le_rfl, tendsto_order]
  constructor
  · intro a ha
    exact .of_forall fun t ↦ ha.trans_le (level_nonneg t)
  · intro b hb
    obtain ⟨n, hn⟩ := (amount_tendsto.eventually (eventually_lt_nhds hb)).exists
    filter_upwards [eventually_lt_nhds (finish_gt_one n)] with t ht
    exact (level_le_amount ht).trans_lt hn

private theorem level_continuousWithinAt {S : Set ℝ≥0} {t : ℝ≥0}
    (hside : ∀ n, t = finish n → S ⊆ Ici t) : ContinuousWithinAt level S t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (level_eq_zero ht.le)
    filter_upwards [(eventually_lt_nhds ht).filter_mono (nhdsWithin_le_nhds (s := S))] with u hu
    exact level_eq_zero hu.le
  · exact level_continuousAt_one.continuousWithinAt
  · have hex : ∃ k, finish k ≤ t := by
      obtain ⟨k, hk⟩ := (finish_tendsto.eventually (eventually_lt_nhds ht)).exists
      exact ⟨k, hk.le⟩
    obtain ⟨n, hn, hlt⟩ : ∃ n, finish n ≤ t ∧ ∀ k < n, t < finish k :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)⟩
    have hlow : ∀ᶠ u in 𝓝[S] t, finish n ≤ u := by
      rcases hn.lt_or_eq with hlt' | heq
      · exact ((eventually_gt_nhds hlt').filter_mono nhdsWithin_le_nhds).mono fun _ hu ↦ hu.le
      · filter_upwards [self_mem_nhdsWithin (s := S)] with u hu
        rw [heq]
        exact hside n heq.symm hu
    have hhigh : ∀ᶠ u in 𝓝[S] t, ∀ k < n, u < finish k := by
      cases n with
      | zero => exact .of_forall (by simp)
      | succ n =>
        filter_upwards [(eventually_lt_nhds (hlt n (Nat.lt_succ_self n))).filter_mono
          (nhdsWithin_le_nhds (s := S))] with u hu k hk
        exact hu.trans_le (finish_anti.antitone (Nat.le_of_lt_succ hk))
    refine (continuousWithinAt_const (b := amount n)).congr_of_eventuallyEq ?_
      (level_eq_of_first hn hlt)
    filter_upwards [hlow, hhigh] with u hu₁ hu₂
    exact level_eq_of_first hu₁ hu₂

private def writes (_ _ : Fin 1) : Set (ℝ≥0 × ℝ≥0) :=
  {p | (∃ k, p = (finish (k + 1), finish k)) ∨
    ∃ k : ℕ, p = (↑(k + 2 : ℕ), ↑(k + 3 : ℕ))}

private noncomputable def trace (t : ℝ≥0) (_ _ : Fin 1) : EReal := level t

-- Only finite inputs occur; the self-map uses `toReal` to extend the update to all of `EReal`.
private noncomputable def update : ↑(univ : Set (Fin 1 → EReal)) → ↑(univ : Set (Fin 1 → EReal)) :=
  fun x ↦ ⟨fun i ↦ (min (2 * (x.val i).toReal) 1 : ℝ), mem_univ _⟩

private theorem finish_mem_changes (j i : Fin 1) (n : ℕ) :
    finish n ∈ Prod.snd '' {p ∈ writes j (id i) | trace p.1 j i ≠ trace p.2 j i} := by
  refine ⟨(finish (n + 1), finish n), ⟨Or.inl ⟨n, rfl⟩, ?_⟩, rfl⟩
  change level (finish (n + 1)) ≠ level (finish n)
  simp only [level_at_finish]
  exact (amount_anti (Nat.lt_succ_self n)).ne

private theorem writes_positive (j m : Fin 1) (p : ℝ≥0 × ℝ≥0) (hp : p ∈ writes j m) : p.1 < p.2 := by
  rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact finish_anti (Nat.lt_succ_self k)
  · change (↑(k + 2 : ℕ) : ℝ≥0) < ↑(k + 3 : ℕ)
    exact_mod_cast (show k + 2 < k + 3 by omega)

private theorem writes_pairwise (j m : Fin 1) :
    (writes j m).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  intro p hp q hq hne
  rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hq with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact Or.inr (finish_anti.antitone hkl)
    · exact (hne rfl).elim
    · exact Or.inl (finish_anti.antitone hlk)
  · left
    change finish k ≤ (↑(l + 2 : ℕ) : ℝ≥0)
    exact (finish_le_two k).trans (by exact_mod_cast (show 2 ≤ l + 2 by omega))
  · right
    change finish l ≤ (↑(k + 2 : ℕ) : ℝ≥0)
    exact (finish_le_two l).trans (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · left
      change (↑(k + 3 : ℕ) : ℝ≥0) ≤ ↑(l + 2 : ℕ)
      exact_mod_cast (show k + 3 ≤ l + 2 by omega)
    · exact (hne rfl).elim
    · right
      change (↑(l + 3 : ℕ) : ℝ≥0) ≤ ↑(k + 2 : ℕ)
      exact_mod_cast (show l + 3 ≤ k + 2 by omega)

-- Every `finish n` really changes the value and has a strictly earlier changing completion.
example : ∀ n, trace (finish n) 0 0 = amount n ∧
    ∃ u < finish n, u ∈ Prod.snd '' {p ∈ writes 0 0 | trace p.1 0 0 ≠ trace p.2 0 0} :=
  fun n ↦ ⟨level_at_finish n, finish (n + 1), finish_anti (Nat.lt_succ_self n),
    finish_mem_changes 0 0 (n + 1)⟩

example : IsTotallyAsynchronousRun id univ update trace writes := by
  apply isTotallyAsynchronousRun_iff.mpr
  refine ⟨writes_positive, writes_pairwise, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro j s t hp
    refine ⟨mem_univ _, fun i _ ↦ ?_⟩
    change level t = ((min (2 * (level s).toReal) 1 : ℝ) : EReal)
    rcases hp with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [level_at_finish, level_at_finish]
      simp only [amount, EReal.toReal_coe]
      have hdouble : (2 : ℝ) * (gain (k + 1) : ℝ) = gain k := by
        push_cast [gain, pow_succ]
        ring
      have hle : (gain k : ℝ) ≤ 1 := by
        calc
          (gain k : ℝ) ≤ (gain 0 : ℝ) := NNReal.coe_le_coe.mpr (gain_anti.antitone (Nat.zero_le k))
          _ = 1 := by norm_num [gain]
      rw [hdouble, min_eq_left hle]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [level_eq_one (by exact_mod_cast (show 2 ≤ k + 3 by omega)),
        level_eq_one (by exact_mod_cast (show 2 ≤ k + 2 by omega))]
      norm_num
  · intro j m s t hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro j i
    refine ⟨?_, ?_, ?_⟩
    · intro s t hst hgap
      have hcut (n : ℕ) : finish n ≤ t ↔ finish n ≤ s := by
        refine ⟨fun ht ↦ le_of_not_gt fun hs ↦ ?_, fun hs ↦ hs.trans hst⟩
        exact Set.disjoint_left.mp hgap ⟨hs, ht⟩ (finish_mem_changes j i n)
      change level t = level s
      simp only [level, hcut]
    · intro t
      exact level_continuousWithinAt (fun _ _ ↦ subset_rfl)
    · intro t ht
      exact level_continuousWithinAt fun n heq ↦ (ht (heq ▸ finish_mem_changes j i n)).elim
  · intro m a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    have hs : (k : ℝ≥0) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast (show k ≤ k + 2 by omega)
    have ht : (k : ℝ≥0) ≤ ↑(k + 3 : ℕ) := by exact_mod_cast (show k ≤ k + 3 by omega)
    exact ⟨_, hk.trans_le ht, fun _ ↦ ⟨_, Or.inr ⟨k, rfl⟩, hk.le.trans hs, le_rfl⟩⟩

end Cslib.Algorithms.Networking.AsynchronousIteration.RightAccumulationTests
