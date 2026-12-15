/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCoupledPrefix
import Mathlib.Topology.Order.LeftRightNhds

/-! # Reading matched step paths from the order of their jumps -/

@[expose] public section

open Set Filter Topology
open scoped NNReal Topology

namespace WantedExt.Biology.LocalCommonReactionPathWanted

/-- The step time can also be specified on a constant cell by taking its right endpoint. -/
lemma HasAtMostOneStep.exists_stepTime {E : Type*} {a b : ℝ≥0} {X : ℝ≥0 → E}
    (h : HasAtMostOneStep a b X) (hab : a < b) :
    ∃ u ∈ Ioc a b, ∀ t ∈ Icc a b, X t = if t < u then X a else X b := by
  rcases h with h | h
  · refine ⟨b, ⟨hab, le_rfl⟩, fun t ht ↦ ?_⟩
    rw [h t ht, h b ⟨hab.le, le_rfl⟩]
    simp
  · exact h

/-- Read the initial value, then update to each reached active cell's right endpoint. -/
noncomputable def readStepPrefix {E : Type*} (s : ℕ → ℝ≥0) (X : ℝ≥0 → E)
    (u : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ → E
  | 0 => X (s 0)
  | m + 1 => by
    classical
    exact if X (s m) ≠ X (s (m + 1)) ∧ u m ≤ t then X (s (m + 1))
      else readStepPrefix s X u t m

private lemma readStepPrefix_after_end {E : Type*} (s : ℕ → ℝ≥0) (X : ℝ≥0 → E)
    (u : ℕ → ℝ≥0) (hs : Monotone s) {K : ℕ} (hu : ∀ m < K, u m ≤ s (m + 1))
    {t : ℝ≥0} (ht : s K ≤ t) : readStepPrefix s X u t K = X (s K) := by
  induction K with
  | zero => rfl
  | succ m ih =>
    have hprev := ih (fun j hj ↦ hu j (hj.trans (Nat.lt_succ_self m)))
      ((hs (Nat.le_succ _)).trans ht)
    have hu' : u m ≤ t := (hu m (Nat.lt_succ_self m)).trans ht
    unfold readStepPrefix
    by_cases h : X (s m) = X (s (m + 1))
    · simp [h, hprev]
    · simp [h, hu']

lemma eq_readStepPrefix {E : Type*} (s : ℕ → ℝ≥0) (X : ℝ≥0 → E) (u : ℕ → ℝ≥0)
    (hs : Monotone s) {K : ℕ} (hu : ∀ m < K, u m ∈ Ioc (s m) (s (m + 1)))
    (hX : ∀ m < K, ∀ t ∈ Icc (s m) (s (m + 1)),
      X t = if t < u m then X (s m) else X (s (m + 1))) {t : ℝ≥0} (ht : t ∈ Icc (s 0) (s K)) :
    X t = readStepPrefix s X u t K := by
  induction K with
  | zero =>
    have ht' : t = s 0 := le_antisymm ht.2 ht.1
    rw [ht']
    rfl
  | succ m ih =>
    have hpre (j : ℕ) (hj : j < m) := hu j (hj.trans (Nat.lt_succ_self m))
    have hxu (j : ℕ) (hj : j < m) := hX j (hj.trans (Nat.lt_succ_self m))
    have hh := hu m (Nat.lt_succ_self m)
    by_cases hst : t ≤ s m
    · rw [ih hpre hxu ⟨ht.1, hst⟩]
      have hu' : ¬u m ≤ t := (hst.trans_lt hh.1).not_ge
      simp [readStepPrefix, hu']
    · have ht' : s m ≤ t := le_of_not_ge hst
      have hprev := readStepPrefix_after_end s X u hs (fun j hj ↦ (hpre j hj).2) ht'
      rw [hX m (Nat.lt_succ_self m) t ⟨ht', ht.2⟩]
      unfold readStepPrefix
      by_cases h : X (s m) = X (s (m + 1))
      · simp [h, hprev]
      · by_cases ht₀ : t < u m
        · simp [h, hprev, ht₀, ht₀.not_ge]
        · simp [h, ht₀, le_of_not_gt ht₀]

/-- **Equal step flags give equal states.** For two paths on matching cells, the value at a
point is determined by which active cells have already made their step. The two time arguments
need not belong to the same cell.

Source: derived here by comparing the ordered prefix updates. -/
theorem eq_of_matching_step_flags {E : Type*} (s : ℕ → ℝ≥0) (X Y : ℝ≥0 → E)
    (u v : ℕ → ℝ≥0) (hs : Monotone s) {K : ℕ} (h : ∀ m ≤ K, X (s m) = Y (s m))
    (hu : ∀ m < K, u m ∈ Ioc (s m) (s (m + 1))) (hv : ∀ m < K, v m ∈ Ioc (s m) (s (m + 1)))
    (hX : ∀ m < K, ∀ t ∈ Icc (s m) (s (m + 1)),
      X t = if t < u m then X (s m) else X (s (m + 1)))
    (hY : ∀ m < K, ∀ t ∈ Icc (s m) (s (m + 1)),
      Y t = if t < v m then Y (s m) else Y (s (m + 1)))
    {p q : ℝ≥0} (hp : p ∈ Icc (s 0) (s K)) (hq : q ∈ Icc (s 0) (s K))
    (hflag : ∀ m < K, X (s m) ≠ X (s (m + 1)) → (u m ≤ p ↔ v m ≤ q)) : X p = Y q := by
  classical
  rw [eq_readStepPrefix s X u hs hu hX hp, eq_readStepPrefix s Y v hs hv hY hq]
  have hr (m : ℕ) (hm : m ≤ K) : readStepPrefix s X u p m = readStepPrefix s Y v q m := by
    induction m with
    | zero => exact h 0 hm
    | succ m ih =>
      have hm' : m ≤ K := Nat.le_of_succ_le hm
      have he : (X (s m) ≠ X (s (m + 1)) ∧ u m ≤ p) ↔
          (Y (s m) ≠ Y (s (m + 1)) ∧ v m ≤ q) := by
        rw [← h m hm', ← h (m + 1) hm]
        exact and_congr_right fun hn ↦ hflag m (Nat.lt_of_succ_le hm) hn
      unfold readStepPrefix
      rw [if_congr he (h (m + 1) hm) (ih hm')]
  exact hr K le_rfl

lemma not_continuousAt_stepTime {d : ℕ} {X : ℝ≥0 → Fin d → ℝ} {a b t : ℝ≥0}
    (ht : t ∈ Ioc a b) (h : X a ≠ X b)
    (hX : ∀ v ∈ Icc a b, X v = if v < t then X a else X b) : ¬ ContinuousAt X t := by
  intro hc
  have htclos : t ∈ closure (Ioo a t) := by
    rw [closure_Ioo ht.1.ne]
    exact ⟨ht.1.le, le_rfl⟩
  let _ : (𝓝[Ioo a t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp htclos
  have h₁ : ∀ᶠ v in 𝓝[Ioo a t] t, v ∈ Ioo a t := self_mem_nhdsWithin
  have he : X =ᶠ[𝓝[Ioo a t] t] fun _ ↦ X a := by
    filter_upwards [h₁] with v hv
    rw [hX v ⟨hv.1.le, hv.2.le.trans ht.2⟩, ite_eq_left (show v < t from hv.2)]
  have hAt : X t = X b := by rw [hX t ⟨ht.1.le, ht.2⟩, ite_eq_right (lt_irrefl _)]
  have hh := tendsto_nhds_unique hc.continuousWithinAt (tendsto_const_nhds.congr' he.symm)
  exact h (hh.symm.trans hAt)

end WantedExt.Biology.LocalCommonReactionPathWanted
