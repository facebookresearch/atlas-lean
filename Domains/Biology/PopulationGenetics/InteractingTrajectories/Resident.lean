/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.ContinuedLines
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resident change times, the resident type and the resident fitness

This module proves the continued-lines representation of Friedl, Nemkin and Tóbiás (Lemma 2.7) in
`continuedLines_representation`, for every ordered input.

The heights are `h_i(s) = max(0, ℓ_i(s) - ℓ^r(s) + 1)` from the birth time `b_i` on (the module of
the continued lines). Since `ℓ^r` is convex, `ℓ_i - ℓ^r + 1` is concave, so once it is at most `0`
after `b_i` it stays so; the first clause of the theorem therefore reads `h_i = ℓ_i - ℓ^r + 1` from
`b_i` until this quantity first reaches `0`, and `h_i = 0` from then on and before `b_i`, as in the
source. The indices at height `1` are the lines on `ℓ^r`, and the left slope `v_j(s-)` of such a
line is `b_j - σ⁻(s)`, with `σ⁻(s)` the smallest slope of the lines on `ℓ^r` at `s`. Hence a line
reaches height `1` from below exactly when the slopes of the lines on `ℓ^r` differ, the resident
type is the steepest of them, and the reductions `v*` add up to the right slope `σ` of `ℓ^r`. The
one-sided derivatives of `ℓ^r` hold because `ℓ^r` is affine on each side of every time.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

variable {t a : ℕ → ℝ} {n : ℕ}

-- The left slope of the envelope at `s`: the smallest slope of the lines on it.
noncomputable def envLeftSlope (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : ℝ :=
  (tops ℓ k s).inf' (tops_nonempty ℓ k s) fun j => (ℓ j).b

-- The right slope of an envelope with a single top line.
theorem envSlope_of_tops_singleton (ℓ : ℕ → Line) {k r : ℕ} {s : ℝ}
    (h : tops ℓ k s = {r}) : envSlope ℓ k s = (ℓ r).b := by
  unfold envSlope
  rw [Finset.sup'_congr (tops_nonempty ℓ k s) h (fun _ _ => rfl)]
  exact Finset.sup'_singleton _

-- The left slope of an envelope with a single top line.
theorem envLeftSlope_of_tops_singleton (ℓ : ℕ → Line) {k r : ℕ} {s : ℝ}
    (h : tops ℓ k s = {r}) : envLeftSlope ℓ k s = (ℓ r).b := by
  unfold envLeftSlope
  rw [Finset.inf'_congr (tops_nonempty ℓ k s) h (fun _ _ => rfl)]
  exact Finset.inf'_singleton _

-- The least index among the lines on the envelope at `s` with the largest slope.
noncomputable def topIndex (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : ℕ :=
  ((tops ℓ k s).filter fun j => (ℓ j).b = envSlope ℓ k s).min' (by
    obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
    exact ⟨r, mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), e1⟩, e2⟩⟩)

-- The left slope is at most the slope of every top line.
theorem envLeftSlope_le {ℓ : ℕ → Line} {k j : ℕ} {s : ℝ} (hj : j ∈ tops ℓ k s) :
    envLeftSlope ℓ k s ≤ (ℓ j).b :=
  inf'_le _ hj

-- The right slope is at least the slope of every top line.
theorem le_envSlope {ℓ : ℕ → Line} {k j : ℕ} {s : ℝ} (hj : j ∈ tops ℓ k s) :
    (ℓ j).b ≤ envSlope ℓ k s :=
  le_sup' (fun j => (ℓ j).b) hj

-- The top lines are the lines equal to the envelope.
theorem mem_tops {ℓ : ℕ → Line} {k j : ℕ} {s : ℝ} :
    j ∈ tops ℓ k s ↔ j ≤ k ∧ (ℓ j).eval s = env ℓ k s := by
  simp [tops]

-- The steepest top line is a top line with the right slope as its slope.
theorem topIndex_mem (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) :
    topIndex ℓ k s ∈ tops ℓ k s ∧ (ℓ (topIndex ℓ k s)).b = envSlope ℓ k s := by
  have := Finset.min'_mem _ (show ((tops ℓ k s).filter fun j => (ℓ j).b = envSlope ℓ k s).Nonempty
    from by
      obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
      exact ⟨r, Finset.mem_filter.2 ⟨mem_tops.2 ⟨hr, e1⟩, e2⟩⟩)
  exact Finset.mem_filter.1 this

-- The steepest top line has an index at most `k`.
theorem topIndex_le (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : topIndex ℓ k s ≤ k :=
  (mem_tops.1 (topIndex_mem ℓ k s).1).1

/-! ### The lines' slopes are nonnegative -/

private theorem line_b_nonneg (ht : IsOrderedInput n t a) {j : ℕ} (hj : j ≤ n) :
    0 ≤ (line t a j).b := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [line_zero]
    | succ k =>
      rw [line_succ]
      obtain ⟨r, hr, -, e2⟩ := exists_top (line t a) k (t (k + 1))
      have := ih r (by omega) (by omega)
      simp only
      linarith [ht.2.2 (k + 1) (by omega) hj, e2 ▸ this]

/-! ### The trajectories at height `1` are the lines on the envelope -/

-- A top line other than `ℓ_0` is born before the time.
theorem birth_le_of_mem_tops (ht : IsOrderedInput n t a) {j : ℕ} {s : ℝ}
    (hj : j ∈ tops (line t a) n s) : birth t j < s ∨ j = 0 := by
  obtain ⟨hjn, he⟩ := mem_tops.1 hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact Or.inr rfl
  · left
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    by_contra hle
    push Not at hle
    have hb : birth t (k + 1) = t (k + 1) := by simp [birth]
    rw [hb] at hle
    have h1 := eval_succ_lt_env (ht.2.2 _ (by omega) hjn) hle
    have h2 : env (line t a) n s = env (line t a) k s :=
      env_eq_of_le ht (k := k) (m := n) (by omega) le_rfl fun _ => hle
    rw [h2] at he
    exact absurd he h1.ne

private theorem clHeight_eq_one_iff (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : 0 ≤ s) : clHeight t a n i s = 1 ↔ i ∈ tops (line t a) n s := by
  constructor
  · intro h
    unfold clHeight at h
    split_ifs at h with hlt
    · norm_num at h
    · have : (line t a i).eval s - env (line t a) n s + 1 = 1 := by
        rcases le_total 0 ((line t a i).eval s - env (line t a) n s + 1) with h0 | h0
        · rwa [max_eq_right h0] at h
        · rw [max_eq_left h0] at h; norm_num at h
      exact mem_tops.2 ⟨hi, by linarith⟩
  · intro hj
    have he := (mem_tops.1 hj).2
    unfold clHeight
    rcases birth_le_of_mem_tops ht hj with hb | rfl
    · rw [ite_eq_right (not_lt.2 hb.le), he]; norm_num
    · have hb0 : birth t 0 = 0 := by simp [birth]
      rw [ite_eq_right (by rw [hb0]; exact not_lt.2 hs), he]; norm_num

-- The indices at height `1` are the top lines.
theorem atOne_eq_tops (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 ≤ s) :
    atOne n t a s = tops (line t a) n s := by
  ext i
  simp only [atOne, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    rw [height_eq_clHeight ht (by omega) hs] at h
    exact (clHeight_eq_one_iff ht (by omega) hs).1 h
  · intro hj
    have hi := (mem_tops.1 hj).1
    refine ⟨by omega, ?_⟩
    rw [height_eq_clHeight ht hi hs]
    exact (clHeight_eq_one_iff ht hi hs).2 hj

/-! ### The segment before a time -/

private theorem leftState_spec {s : ℝ} (hs : 0 < s) :
    (state n t a (leftStateIndex n t a s)).time < s ∧
      ∀ c ∈ candidates n t (state n t a (leftStateIndex n t a s)), s ≤ c := by
  set k := leftStateIndex n t a s with hkdef
  have hP0 : (state n t a 0).time < s := by rw [state_zero]; exact hs
  have hk : (state n t a k).time < s :=
    Nat.findGreatest_spec (P := fun m => (state n t a m).time < s) (n := fuel n) (Nat.zero_le _) hP0
  have hkF : k ≤ fuel n := Nat.findGreatest_le _
  refine ⟨hk, fun c hc => ?_⟩
  have hne : (candidates n t (state n t a k)).Nonempty := ⟨c, hc⟩
  have hτ : nextTime n t (state n t a k) = some ((candidates n t _).min' hne) := by
    rw [nextTime, dite_eq_left_of_eq_true (eq_true hne)]
  refine le_trans ?_ (min'_le _ _ hc)
  by_cases hkF' : k < fuel n
  · have hnot := Nat.findGreatest_is_greatest (P := fun m => (state n t a m).time < s)
      (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkF')
    have e : state n t a (k + 1) = step n t a (state n t a k) ((candidates n t _).min' hne) := by
      rw [state_succ, advance_of_some hτ]
    rw [e] at hnot
    push Not at hnot
    exact hnot
  · have : k = fuel n := le_antisymm hkF (not_lt.1 hkF')
    have h2 := nextTime_state_fuel (t := t) (a := a) (n := n)
    rw [← this, hτ] at h2
    exact absurd h2 (by simp)

/-! ### The tops at a time and the left slopes -/

-- On the segment of the last state before `s > 0`, the tops at `s` are alive lines of that state at
-- least as steep as its top line `ℓ_r`, the envelope's left slope at `s` is `b_r`, and the left
-- slope of each top `j` is `b_j - b_r`.
private theorem segment_left (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 < s) :
    ∃ r ≤ n, (∀ j ∈ tops (line t a) n s,
        (state n t a (leftStateIndex n t a s)).Alive j ∧ (line t a r).b ≤ (line t a j).b ∧
        leftSlope n t a j s = (line t a j).b - (line t a r).b) ∧
      r ∈ tops (line t a) n s ∧ envLeftSlope (line t a) n s = (line t a r).b ∧
      (line t a r).b = envSlope (line t a) (state n t a (leftStateIndex n t a s)).born
        (state n t a (leftStateIndex n t a s)).time ∧
      ∃ τ < s, 0 ≤ τ ∧ ∀ u ∈ Icc τ s, env (line t a) n u = (line t a r).eval u := by
  obtain ⟨hlt, hge⟩ := leftState_spec (n := n) (t := t) (a := a) hs
  set S := state n t a (leftStateIndex n t a s)
  have hI : Inv (t := t) (a := a) n S := inv_state ht _
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) S.born S.time
  have hbirth : ∀ u, u ≤ s → S.born < n → u ≤ t (S.born + 1) := fun u hu hb =>
    hu.trans ((hge _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))).trans
      (max_le (hI.next_birth hb) le_rfl))
  have hc1 : ∀ u, u ≤ s → ∀ i, S.Alive i → 0 < S.slope i →
      u ≤ S.time + (1 - S.height i) / S.slope i := fun u hu i hi hp =>
    hu.trans (hge _ (mem_candidates.2 (Or.inr (Or.inl ⟨i, hi, hp, rfl⟩))))
  have hEn : ∀ u, u ≤ s → env (line t a) n u = env (line t a) S.born u := fun u hu =>
    env_eq_of_le ht hI.born_le le_rfl (hbirth u hu)
  have hEr : ∀ u ∈ Icc S.time s, env (line t a) n u = (line t a r).eval u := fun u hu => by
    rw [hEn u hu.2]; exact hI.env_eq_top hr e1 e2 hu.1 (hc1 u hu.2)
  have hrn : r ≤ n := hr.trans hI.born_le
  have hrtop : r ∈ tops (line t a) n s := mem_tops.2 ⟨hrn, (hEr s ⟨hlt.le, le_rfl⟩).symm⟩
  -- each top at `s` is an alive line of `S`, at least as steep as `ℓ_r`
  have htop : ∀ j ∈ tops (line t a) n s, S.Alive j ∧ (line t a r).b ≤ (line t a j).b := by
    intro j hj
    obtain ⟨hjn, he⟩ := mem_tops.1 hj
    have hjb : j ≤ S.born := by
      by_contra hgt
      push Not at hgt
      have hj0 : j ≠ 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hsk : s ≤ t (k + 1) := by
        have h1 := hbirth s le_rfl (by omega)
        rcases (show S.born + 1 ≤ k + 1 by omega).lt_or_eq with h | h
        · exact h1.trans (ht.2.1 _ _ (by omega) h hjn).le
        · rw [← h]; exact h1
      have h1 := eval_succ_lt_env (ht.2.2 _ (by omega) hjn) hsk
      have h2 : env (line t a) n s = env (line t a) k s :=
        env_eq_of_le ht (k := k) (m := n) (by omega) le_rfl fun _ => hsk
      rw [h2] at he
      exact absurd he h1.ne
    have hal : S.Alive j := by
      refine ⟨hjb, fun hd => ?_⟩
      obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hd
      have := hdom s hlt.le
      have := eval_le_env (line t a) (hk.trans hI.born_le) s
      linarith
    refine ⟨hal, ?_⟩
    by_contra hb
    push Not at hb
    have hle := eval_le_env (line t a) hjb S.time
    rw [← e1] at hle
    have key := Line.eval_sub_eval (line t a j) (line t a r) S.time s
    have hs' : (line t a j).eval s = (line t a r).eval s := by rw [he, hEr s ⟨hlt.le, le_rfl⟩]
    nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 hlt)]
  have hleft : envLeftSlope (line t a) n s = (line t a r).b :=
    le_antisymm (envLeftSlope_le hrtop) (le_inf' _ _ fun j hj => (htop j hj).2)
  refine ⟨r, hrn, fun j hj => ⟨(htop j hj).1, (htop j hj).2, ?_⟩, hrtop, hleft, e2,
    S.time, hlt, hI.time_nonneg, hEr⟩
  rw [leftSlope, hI.alive_slope j (htop j hj).1, ← e2]

-- The left slope `v_j(s-)` of a trajectory on the envelope at `s > 0` is `b_j` minus the envelope's
-- left slope.
private theorem leftSlope_eq (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 < s) {j : ℕ}
    (hj : j ∈ tops (line t a) n s) :
    leftSlope n t a j s = (line t a j).b - envLeftSlope (line t a) n s := by
  obtain ⟨r, -, hall, -, hleft, -⟩ := segment_left ht hs
  rw [hleft]; exact (hall j hj).2.2

-- The left slope `v_j(s-)` of a trajectory at a positive height at `s > 0` is `b_j` minus the
-- envelope's left slope.
private theorem leftSlope_of_height_pos (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 < s) {j : ℕ}
    (hj : j ≤ n) (hh : 0 < height n t a j s) :
    leftSlope n t a j s = (line t a j).b - envLeftSlope (line t a) n s := by
  obtain ⟨hlt, hge⟩ := leftState_spec (n := n) (t := t) (a := a) hs
  obtain ⟨r, -, -, -, hleft, e2, -⟩ := segment_left ht hs
  set S := state n t a (leftStateIndex n t a s)
  have hI : Inv (t := t) (a := a) n S := inv_state ht _
  rw [height_eq_clHeight ht hj hs.le, clHeight] at hh
  have hbs : ¬s < birth t j := fun h => by rw [ite_eq_left h] at hh; exact lt_irrefl 0 hh
  rw [ite_eq_right hbs] at hh
  have hq : 0 < (line t a j).eval s - env (line t a) n s + 1 := by
    rcases le_or_gt ((line t a j).eval s - env (line t a) n s + 1) 0 with h | h
    · rw [max_eq_left h] at hh; exact absurd hh (lt_irrefl 0)
    · exact h
  have hal : S.Alive j := by
    refine ⟨?_, fun hd => ?_⟩
    · by_contra hgt
      push Not at hgt
      have hj0 : j ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hb : S.born < n := by omega
      have h1 := (hge _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))).trans
        (max_le (hI.next_birth hb) le_rfl)
      have hsm : s ≤ t (m + 1) := by
        rcases (show S.born + 1 ≤ m + 1 by omega).lt_or_eq with h | h
        · exact h1.trans (ht.2.1 _ _ (by omega) h hj).le
        · rw [← h]; exact h1
      have hbm : birth t (m + 1) = t (m + 1) := by simp [birth]
      rw [hbm] at hbs
      have heq : s = t (m + 1) := le_antisymm hsm (not_lt.1 hbs)
      rw [heq, eval_succ_start, env_eq_of_le ht (k := m) (m := n) (by omega) le_rfl
        fun _ => le_rfl] at hq
      linarith
    · obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hd
      have := hdom s hlt.le
      have := eval_le_env (line t a) (hk.trans hI.born_le) s
      linarith
  rw [leftSlope, hI.alive_slope j hal, ← e2, hleft]

-- The resident type is the steepest top line.
theorem residentType_eq_topIndex (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 < s) :
    residentType n t a s = topIndex (line t a) n s := by
  have hA := atOne_eq_tops ht hs.le
  have hne : (atOne n t a s).Nonempty := hA ▸ tops_nonempty _ _ _
  rw [residentType, ite_eq_right (not_le.2 hs), dite_eq_left_of_eq_true (eq_true hne), topIndex]
  congr 1
  ext i
  simp only [Finset.mem_filter, hA]
  constructor
  · rintro ⟨hi, hmax⟩
    refine ⟨hi, le_antisymm (le_envSlope hi) ?_⟩
    obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) n s
    have hrt : r ∈ tops (line t a) n s := mem_tops.2 ⟨hr, e1⟩
    have := hmax r hrt
    rw [leftSlope_eq ht hs hrt, leftSlope_eq ht hs hi] at this
    linarith
  · rintro ⟨hi, hb⟩
    refine ⟨hi, fun j hj => ?_⟩
    rw [leftSlope_eq ht hs hj, leftSlope_eq ht hs hi, hb]
    linarith [le_envSlope hj]

/-! ### Resident change times -/

private theorem clHeight_le_one {i : ℕ} (hi : i ≤ n) (s : ℝ) : clHeight t a n i s ≤ 1 := by
  unfold clHeight
  split_ifs
  · norm_num
  · exact max_le zero_le_one (by linarith [eval_le_env (line t a) hi s])

-- **Resident change times are the slope changes of the envelope.**
private theorem isResidentChangeTime_iff (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 < s) :
    IsResidentChangeTime n t a s ↔ envLeftSlope (line t a) n s < envSlope (line t a) n s := by
  obtain ⟨r, hrn, hall, hrtop, hleft, -, τ, hτs, hτ0, hEr⟩ := segment_left ht hs
  rw [hleft]
  constructor
  · rintro ⟨i, hi1, hin, h1, δ, hδ, hbelow⟩
    have hit : i ∈ tops (line t a) n s := by
      rw [← atOne_eq_tops ht hs.le]; exact mem_filter.2 ⟨mem_range.2 (by omega), h1⟩
    obtain ⟨-, hbr, -⟩ := hall i hit
    rcases hbr.lt_or_eq with hlt | heq
    · exact hlt.trans_le (le_envSlope hit)
    · exfalso
      set u := max τ (s - δ) + (s - max τ (s - δ)) / 2
      have hm : max τ (s - δ) < s := max_lt hτs (by linarith)
      have hu1 : max τ (s - δ) < u := by simp only [u]; linarith
      have hu2 : u < s := by simp only [u]; linarith
      have hτu : τ < u := (le_max_left _ _).trans_lt hu1
      have hδu : s - δ < u := (le_max_right _ _).trans_lt hu1
      have he : (line t a i).eval s = (line t a r).eval s := by
        rw [(mem_tops.1 hit).2, hEr s ⟨hτs.le, le_rfl⟩]
      have hiu : (line t a i).eval u = env (line t a) n u := by
        rw [hEr u ⟨hτu.le, hu2.le⟩]
        have := Line.eval_sub_eval (line t a i) (line t a r) s u
        rw [← heq] at this; linarith
      have : height n t a i u = 1 := by
        rw [height_eq_clHeight ht hin (hτ0.trans hτu.le)]
        exact (clHeight_eq_one_iff ht hin (hτ0.trans hτu.le)).2 (mem_tops.2 ⟨hin, hiu⟩)
      exact absurd (hbelow u ⟨hδu, hu2⟩) (by rw [this]; exact lt_irrefl 1)
  · intro hlt
    obtain ⟨j, hjn, e1, e2⟩ := exists_top (line t a) n s
    have hjt : j ∈ tops (line t a) n s := mem_tops.2 ⟨hjn, e1⟩
    have hbj : (line t a r).b < (line t a j).b := e2 ▸ hlt
    have hj0 : j ≠ 0 := by
      rintro rfl
      have := line_b_nonneg ht hrn
      rw [line_zero] at hbj
      exact absurd hbj (not_lt.2 this)
    refine ⟨j, by omega, hjn, ?_, s - τ, by linarith, fun u hu => ?_⟩
    · rw [height_eq_clHeight ht hjn hs.le]
      exact (clHeight_eq_one_iff ht hjn hs.le).2 hjt
    · have hu0 : 0 ≤ u := hτ0.trans (by linarith [hu.1])
      have he : (line t a j).eval s = (line t a r).eval s := by
        rw [e1, hEr s ⟨hτs.le, le_rfl⟩]
      have hlt' : (line t a j).eval u < env (line t a) n u := by
        rw [hEr u ⟨by linarith [hu.1], hu.2.le⟩]
        have := Line.eval_sub_eval (line t a j) (line t a r) s u
        nlinarith [mul_pos (sub_pos.2 hbj) (sub_pos.2 hu.2)]
      rw [height_eq_clHeight ht hjn hu0]
      refine lt_of_le_of_ne (clHeight_le_one hjn u) fun h => ?_
      have := (mem_tops.1 ((clHeight_eq_one_iff ht hjn hu0).1 h)).2
      exact hlt'.ne this

/-! ### The resident fitness is the envelope's right slope -/

-- Up to the next birth time, the later lines do not change the right slope.
theorem envSlope_eq_of_le (ht : IsOrderedInput n t a) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n)
    {s : ℝ} (hs : k < n → s ≤ t (k + 1)) : envSlope (line t a) m s = envSlope (line t a) k s := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hm' : m + 1 ≤ n := hm
    have hs' : s ≤ t (m + 1) := by
      have h1 := hs (by omega)
      rcases (show k + 1 ≤ m + 1 by omega).lt_or_eq with h | h
      · exact h1.trans (ht.2.1 _ _ (by omega) h hm').le
      · rw [← h]; exact h1
    rw [show envSlope (line t a) (m + 1) s = envSlope (line t a) m s from
      Finset.sup'_congr _ (tops_succ_of_lt _ (eval_succ_lt_env (ht.2.2 _ (by omega) hm') hs'))
        fun _ _ => rfl, ih (by omega)]

-- The right slope of the envelope at time `0` is `0`.
theorem envSlope_zero_time (ht : IsOrderedInput n t a) : envSlope (line t a) n 0 = 0 := by
  rw [envSlope_eq_of_le ht (k := 0) (Nat.zero_le _) le_rfl fun h => ht.1 h, envSlope_zero,
    line_zero]

-- At an event, the reduction `v*` of a resident change is the increase of the envelope's right
-- slope, which does not change at the other events.
private theorem Inv.jump_eq (ht : IsOrderedInput n t a) {S : State} (hI : Inv (t := t) (a := a) n S)
    {τ' : ℝ} (hτ : nextTime n t S = some τ') :
    (if IsChangeAt S τ' then vstar S τ' else 0) =
      envSlope (line t a) n τ' - envSlope (line t a) n S.time := by
  obtain ⟨hmem, hmin⟩ := nextTime_spec hτ
  have hle := hI.time_le_of_mem hmem
  have hb' : S.born < n → τ' ≤ t (S.born + 1) := fun hb =>
    (hmin _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))).trans (max_le (hI.next_birth hb) le_rfl)
  have hc1 : ∀ i, S.Alive i → 0 < S.slope i → τ' ≤ S.time + (1 - S.height i) / S.slope i :=
    fun i hi hp => hmin _ (mem_candidates.2 (Or.inr (Or.inl ⟨i, hi, hp, rfl⟩)))
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) S.born S.time
  have hEr := hI.env_eq_top hr e1 e2 hle hc1
  have htops := hI.tops_eq_topSet e1 e2 hle hEr
  have hn1 : envSlope (line t a) n τ' = envSlope (line t a) S.born τ' :=
    envSlope_eq_of_le ht hI.born_le le_rfl hb'
  have hn0 : envSlope (line t a) n S.time = envSlope (line t a) S.born S.time :=
    envSlope_eq_of_le ht hI.born_le le_rfl fun hb => hI.next_birth hb
  rw [hn1, hn0, ← e2]
  have hrT : r ∈ topSet S τ' := by
    rw [← htops]; exact mem_filter.2 ⟨mem_range.2 (by omega), hEr.symm⟩
  have hslT : ∀ j ∈ topSet S τ', S.slope j = (line t a j).b - (line t a r).b := fun j hj => by
    rw [hI.alive_slope j (mem_filter.1 (mem_filter.1 hj).1).2, ← e2]
  have hEnvSlope : envSlope (line t a) S.born τ' =
      (topSet S τ').sup' ⟨r, hrT⟩ fun j => (line t a j).b := by
    unfold envSlope; exact Finset.sup'_congr _ htops fun _ _ => rfl
  split_ifs with hch
  · rw [vstar, dite_eq_left_of_eq_true (eq_true ⟨r, hrT⟩), hEnvSlope]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [hslT j hj]; linarith [Finset.le_sup' (fun j => (line t a j).b) hj]
    · obtain ⟨j, hj, e⟩ := exists_mem_eq_sup' ⟨r, hrT⟩ fun j => (line t a j).b
      rw [e]
      have := Finset.le_sup' S.slope hj
      rw [hslT j hj] at this
      linarith
  · have : envSlope (line t a) S.born τ' = (line t a r).b := by
      apply le_antisymm
      · rw [hEnvSlope]
        refine Finset.sup'_le _ _ fun j hj => ?_
        by_contra hgt
        push Not at hgt
        exact hch ⟨j, (mem_filter.1 hj).1, by rw [hslT j hj]; linarith, (mem_filter.1 hj).2⟩
      · exact b_le_envSlope _ hr hEr.symm
    rw [this]; ring

private theorem sum_changeJump (ht : IsOrderedInput n t a) (k : ℕ) :
    ∑ m ∈ range k, changeJump n t a m = envSlope (line t a) n (state n t a k).time := by
  induction k with
  | zero => rw [Finset.sum_range_zero, state_zero]; exact (envSlope_zero_time ht).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, changeJump]
    split
    · next τ' hτ =>
      rw [(inv_state ht k).jump_eq ht hτ, state_succ, advance_of_some hτ]
      simp only [step]; ring
    · next hτ =>
      rw [state_succ, advance_eq_self hτ]; ring

-- The state at `s` is not after `s`, and its candidates are after `s`.
theorem state_spec {s : ℝ} (hs : 0 ≤ s) :
    (state n t a (stateIndex n t a s)).time ≤ s ∧
      ∀ c ∈ candidates n t (state n t a (stateIndex n t a s)), s < c := by
  set k := stateIndex n t a s with hkdef
  have hP0 : (state n t a 0).time ≤ s := by rw [state_zero]; exact hs
  have hk : (state n t a k).time ≤ s :=
    Nat.findGreatest_spec (P := fun m => (state n t a m).time ≤ s) (n := fuel n) (Nat.zero_le _) hP0
  have hkF : k ≤ fuel n := Nat.findGreatest_le _
  refine ⟨hk, fun c hc => ?_⟩
  have hne : (candidates n t (state n t a k)).Nonempty := ⟨c, hc⟩
  have hτ : nextTime n t (state n t a k) = some ((candidates n t _).min' hne) := by
    rw [nextTime, dite_eq_left_of_eq_true (eq_true hne)]
  refine lt_of_lt_of_le ?_ (min'_le _ _ hc)
  by_cases hkF' : k < fuel n
  · have hnot := Nat.findGreatest_is_greatest (P := fun m => (state n t a m).time ≤ s)
      (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkF')
    have e : state n t a (k + 1) = step n t a (state n t a k) ((candidates n t _).min' hne) := by
      rw [state_succ, advance_of_some hτ]
    rw [e] at hnot
    push Not at hnot
    exact hnot
  · have : k = fuel n := le_antisymm hkF (not_lt.1 hkF')
    have h2 := nextTime_state_fuel (t := t) (a := a) (n := n)
    rw [← this, hτ] at h2
    exact absurd h2 (by simp)

-- The right slope at `s ≥ 0` is the top slope of the state at `s`.
theorem envSlope_at_state (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 ≤ s) :
    envSlope (line t a) n s = envSlope (line t a) (state n t a (stateIndex n t a s)).born
      (state n t a (stateIndex n t a s)).time := by
  obtain ⟨hle, hgt⟩ := state_spec (n := n) (t := t) (a := a) hs
  set S := state n t a (stateIndex n t a s)
  have hI : Inv (t := t) (a := a) n S := inv_state ht _
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) S.born S.time
  have hbirth : S.born < n → s ≤ t (S.born + 1) := fun hb =>
    (hgt _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))).le.trans (max_le (hI.next_birth hb) le_rfl)
  have hc1 : ∀ i, S.Alive i → 0 < S.slope i → s < S.time + (1 - S.height i) / S.slope i :=
    fun i hi hp => hgt _ (mem_candidates.2 (Or.inr (Or.inl ⟨i, hi, hp, rfl⟩)))
  have hEr : env (line t a) S.born s = (line t a r).eval s :=
    hI.env_eq_top hr e1 e2 hle fun i hi hp => (hc1 i hi hp).le
  rw [envSlope_eq_of_le ht hI.born_le le_rfl hbirth, ← e2]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    obtain ⟨hjb, he⟩ := mem_tops.1 hj
    by_contra hgtb
    push Not at hgtb
    have hal : S.Alive j := by
      refine ⟨hjb, fun hd => ?_⟩
      obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hd
      have := hdom s hle
      have := eval_le_env (line t a) hk s
      linarith
    have hh := hI.alive_height j hal
    have hv := hI.alive_slope j hal
    rw [← e1] at hh
    rw [← e2] at hv
    have hvpos : 0 < S.slope j := by rw [hv]; linarith
    have hc := hc1 j hal hvpos
    have key := Line.eval_sub_eval (line t a j) (line t a r) S.time s
    have hsj : (line t a j).eval s = (line t a r).eval s := by rw [he, hEr]
    have : (1 - S.height j) / S.slope j = s - S.time := by
      rw [div_eq_iff hvpos.ne', hh, hv]
      linarith
    linarith
  · exact b_le_envSlope _ hr hEr.symm

-- **The resident fitness is the envelope's right slope.**
private theorem residentFitness_eq (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 ≤ s) :
    residentFitness n t a s = envSlope (line t a) n s := by
  rw [residentFitness, sum_changeJump ht, envSlope_at_state ht hs]
  have hI : Inv (t := t) (a := a) n (state n t a (stateIndex n t a s)) := inv_state ht _
  exact envSlope_eq_of_le ht hI.born_le le_rfl fun hb => hI.next_birth hb

/-! ### One-sided derivatives of the envelope -/

section Deriv

variable (ℓ : ℕ → Line) (k : ℕ) (s : ℝ)

-- The gap of the line `ℓ_j` below the envelope at `s`, divided by its slope difference.
private noncomputable def gapRatio (σ : ℝ) (j : ℕ) : ℝ :=
  if (ℓ j).eval s = env ℓ k s then 1 else (env ℓ k s - (ℓ j).eval s) / (|(ℓ j).b - σ| + 1)

private theorem gapRatio_pos (σ : ℝ) (j : ℕ) (hj : j ≤ k) : 0 < gapRatio ℓ k s σ j := by
  unfold gapRatio
  split_ifs with h
  · exact one_pos
  · have := eval_le_env ℓ hj s
    exact div_pos (lt_of_le_of_ne (by linarith) (fun e => h (by linarith))) (by positivity)

-- The envelope is affine with slope `σ` on `[s, s + δ]` (or on `[s - δ, s]` with `σ` the left
-- slope), for some `δ > 0`.
private theorem exists_env_affine (right : Bool) :
    ∃ δ, 0 < δ ∧ ∀ u, (if right then s ≤ u ∧ u ≤ s + δ else s - δ ≤ u ∧ u ≤ s) →
      env ℓ k u = env ℓ k s +
        (if right then envSlope ℓ k s else envLeftSlope ℓ k s) * (u - s) := by
  set σ := if right then envSlope ℓ k s else envLeftSlope ℓ k s with hσdef
  set δ := (range (k + 1)).inf' nonempty_range_add_one (gapRatio ℓ k s σ) with hδdef
  have hδ : 0 < δ := by
    obtain ⟨j, hj, e⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := k)) (gapRatio ℓ k s σ)
    rw [hδdef, e]; exact gapRatio_pos ℓ k s σ j (by simpa [Nat.lt_succ_iff] using hj)
  refine ⟨δ, hδ, fun u hu => le_antisymm ?_ ?_⟩
  · refine env_le_of_forall ℓ fun j hj => ?_
    have hδj : δ ≤ gapRatio ℓ k s σ j := inf'_le _ (mem_range.2 (by omega))
    have hjt : (ℓ j).eval s ≤ env ℓ k s := eval_le_env ℓ hj s
    have ev : (ℓ j).eval u = (ℓ j).eval s + (ℓ j).b * (u - s) := by unfold Line.eval; ring
    rw [ev]
    by_cases htop : (ℓ j).eval s = env ℓ k s
    · have hjT : j ∈ tops ℓ k s := mem_tops.2 ⟨hj, htop⟩
      rw [htop]
      cases right
      · simp only [Bool.false_eq_true, ite_false] at hu hσdef
        have : envLeftSlope ℓ k s ≤ (ℓ j).b := envLeftSlope_le hjT
        rw [hσdef]
        nlinarith [hu.2]
      · simp only [ite_true] at hu hσdef
        have : (ℓ j).b ≤ envSlope ℓ k s := le_envSlope hjT
        rw [hσdef]
        nlinarith [hu.1]
    · have hg : δ ≤ (env ℓ k s - (ℓ j).eval s) / (|(ℓ j).b - σ| + 1) := by
        have := hδj; unfold gapRatio at this; rwa [ite_eq_right htop] at this
      have hpos : 0 < |(ℓ j).b - σ| + 1 := by positivity
      rw [le_div_iff₀ hpos] at hg
      have habs : ((ℓ j).b - σ) * (u - s) ≤ |(ℓ j).b - σ| * |u - s| := by
        rw [← abs_mul]; exact le_abs_self _
      have hus : |u - s| ≤ δ := by
        cases right
        · simp only [Bool.false_eq_true, ite_false] at hu
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        · simp only [ite_true] at hu
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      nlinarith [abs_nonneg ((ℓ j).b - σ), abs_nonneg (u - s)]
  · cases right
    · obtain ⟨r, hr, e⟩ := exists_mem_eq_inf' (tops_nonempty ℓ k s) fun j => (ℓ j).b
      obtain ⟨hrk, he⟩ := mem_tops.1 hr
      have h1 := eval_le_env ℓ hrk u
      have ev : (ℓ r).eval u = (ℓ r).eval s + (ℓ r).b * (u - s) := by unfold Line.eval; ring
      have hσ : σ = (ℓ r).b := by
        rw [hσdef]; simp only [Bool.false_eq_true, ite_false, envLeftSlope]; exact e
      rw [hσ, ← he]; linarith
    · obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
      have h1 := eval_le_env ℓ hr u
      have ev : (ℓ r).eval u = (ℓ r).eval s + (ℓ r).b * (u - s) := by unfold Line.eval; ring
      have hσ : σ = (ℓ r).b := by rw [hσdef]; simp only [ite_true]; exact e2.symm
      rw [hσ, ← e1]; linarith

private theorem hasDerivWithinAt_env_Ici :
    HasDerivWithinAt (env ℓ k) (envSlope ℓ k s) (Ici s) s := by
  obtain ⟨δ, hδ, h⟩ := exists_env_affine ℓ k s true
  simp only [ite_true] at h
  have hlin : HasDerivWithinAt (fun u => env ℓ k s + envSlope ℓ k s * (u - s))
      (envSlope ℓ k s) (Ici s) s := by
    have := (((hasDerivAt_id s).sub_const s).const_mul (envSlope ℓ k s)).const_add (env ℓ k s)
    simpa using this.hasDerivWithinAt
  refine hlin.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ico_mem_nhdsGE (show s < s + δ by linarith)] with u hu
  exact h u ⟨hu.1, hu.2.le⟩

private theorem hasDerivWithinAt_env_Iic :
    HasDerivWithinAt (env ℓ k) (envLeftSlope ℓ k s) (Iic s) s := by
  obtain ⟨δ, hδ, h⟩ := exists_env_affine ℓ k s false
  simp only [Bool.false_eq_true, ite_false] at h
  have hlin : HasDerivWithinAt (fun u => env ℓ k s + envLeftSlope ℓ k s * (u - s))
      (envLeftSlope ℓ k s) (Iic s) s := by
    have := (((hasDerivAt_id s).sub_const s).const_mul (envLeftSlope ℓ k s)).const_add
      (env ℓ k s)
    simpa using this.hasDerivWithinAt
  refine hlin.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ioc_mem_nhdsLE (show s - δ < s by linarith)] with u hu
  exact h u ⟨hu.1.le, hu.2⟩

end Deriv

/-! ### The page form of the heights -/

private theorem env_convex_comb (ℓ : ℕ → Line) (k : ℕ) {x y c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    env ℓ k (c * x + (1 - c) * y) ≤ c * env ℓ k x + (1 - c) * env ℓ k y := by
  refine env_le_of_forall ℓ fun j hj => ?_
  have hx := eval_le_env ℓ hj x
  have hy := eval_le_env ℓ hj y
  have e : (ℓ j).eval (c * x + (1 - c) * y) = c * (ℓ j).eval x + (1 - c) * (ℓ j).eval y := by
    unfold Line.eval; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hx h0,
    mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1 - c)]

-- Once `ℓ_i - ℓ^r + 1` is at most `0` after a nonnegative value, it stays at most `0`.
theorem quantity_nonpos (i : ℕ) {x e s : ℝ}
    (hx : 0 ≤ (line t a i).eval x - env (line t a) n x + 1) (hxe : x < e) (hes : e ≤ s)
    (he : (line t a i).eval e - env (line t a) n e + 1 ≤ 0) :
    (line t a i).eval s - env (line t a) n s + 1 ≤ 0 := by
  have hsx : 0 < s - x := by linarith
  set c := (s - e) / (s - x) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hsx.le
  have hc1 : c < 1 := (div_lt_one hsx).2 (by linarith)
  have hecomb : e = c * x + (1 - c) * s := by
    rw [hc]; field_simp; ring
  have hconv := env_convex_comb (line t a) n (x := x) (y := s) hc0 hc1.le
  rw [← hecomb] at hconv
  have hlin : (line t a i).eval e = c * (line t a i).eval x + (1 - c) * (line t a i).eval s := by
    rw [hecomb]; unfold Line.eval; ring
  by_contra hpos
  push Not at hpos
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - c) hpos, mul_nonneg hc0 hx]

-- Between a nonnegative and a positive value, `ℓ_i - ℓ^r + 1` is positive.
theorem quantity_pos_between (i : ℕ) {x u y : ℝ}
    (hx : 0 ≤ (line t a i).eval x - env (line t a) n x + 1)
    (hy : 0 < (line t a i).eval y - env (line t a) n y + 1) (hxu : x < u) (huy : u ≤ y) :
    0 < (line t a i).eval u - env (line t a) n u + 1 := by
  rcases huy.lt_or_eq with huy | rfl
  · have hyx : 0 < y - x := by linarith
    set c := (y - u) / (y - x) with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hyx.le
    have hc1 : c < 1 := (div_lt_one hyx).2 (by linarith)
    have hucomb : u = c * x + (1 - c) * y := by
      rw [hc]; field_simp; ring
    have hconv := env_convex_comb (line t a) n (x := x) (y := y) hc0 hc1.le
    rw [← hucomb] at hconv
    have hlin : (line t a i).eval u = c * (line t a i).eval x + (1 - c) * (line t a i).eval y := by
      rw [hucomb]; unfold Line.eval; ring
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - c) hy, mul_nonneg hc0 hx]
  · exact hy

-- At the birth time, `ℓ_i - ℓ^r + 1` is nonnegative.
theorem quantity_birth_nonneg (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) :
    0 ≤ (line t a i).eval (birth t i) - env (line t a) n (birth t i) + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hb : birth t 0 = 0 := by simp [birth]
    rw [hb, env_eq_of_le ht (k := 0) (Nat.zero_le _) le_rfl fun h => ht.1 h, env_zero]
    norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hb : birth t (k + 1) = t (k + 1) := by simp [birth]
    rw [hb, eval_succ_start, env_eq_of_le ht (k := k) (m := n) (by omega) le_rfl fun _ => le_rfl]
    linarith

open scoped Classical in
-- The height of the trajectory `i` in the page's form.
private theorem height_eq_page (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : 0 ≤ s) :
    height n t a i s =
      if s < birth t i then 0
      else if ∃ e ∈ Ioc (birth t i) s, (line t a i).eval e - env (line t a) n e + 1 ≤ 0 then 0
      else (line t a i).eval s - env (line t a) n s + 1 := by
  rw [height_eq_clHeight ht hi hs, clHeight]
  split_ifs with h1 h2
  · rfl
  · obtain ⟨e, ⟨he1, he2⟩, he⟩ := h2
    exact max_eq_left (quantity_nonpos i (quantity_birth_nonneg ht hi) he1 he2 he)
  · push Not at h2
    apply max_eq_right
    push Not at h1
    rcases h1.lt_or_eq with hlt | heq
    · exact (h2 s ⟨hlt, le_rfl⟩).le
    · rw [← heq]; exact quantity_birth_nonneg ht hi

/-! ### No resident change at a time `s ≤ 0` -/

private theorem stateIndex_neg (ht : IsOrderedInput n t a) {s : ℝ} (hs : s < 0) :
    stateIndex n t a s = 0 := by
  unfold stateIndex
  refine Nat.findGreatest_eq_zero_iff.2 fun {m} _ _ hle => ?_
  have := (inv_state ht m).time_nonneg
  exact absurd (this.trans hle) (not_le.2 hs)

-- The birth times of an ordered input are nonnegative.
theorem t_nonneg (ht : IsOrderedInput n t a) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) : 0 ≤ t i := by
  rcases h1.lt_or_eq with h | rfl
  · exact (ht.1 (by omega)).trans (ht.2.1 1 i le_rfl h hi).le
  · exact ht.1 hi

private theorem not_isResidentChangeTime_of_nonpos (ht : IsOrderedInput n t a) {s : ℝ}
    (hs : s ≤ 0) :
    ¬IsResidentChangeTime n t a s := by
  rintro ⟨i, hi1, hin, h1, -⟩
  rcases hs.lt_or_eq with hlt | rfl
  · rw [height, stateIndex_neg ht hlt, state_zero] at h1
    simp only [initState] at h1
    rw [ite_eq_right (by omega)] at h1
    norm_num at h1
  · rw [height_eq_clHeight ht hin le_rfl] at h1
    have hT := (clHeight_eq_one_iff ht hin le_rfl).1 h1
    rcases birth_le_of_mem_tops ht hT with hb | h0
    · have hb' : birth t i = t i := by simp [birth]; omega
      rw [hb'] at hb
      exact absurd (t_nonneg ht hi1 hin) (not_le.2 hb)
    · omega

-- At a resident change time, every trajectory at a positive height changes its slope.
theorem leftSlope_ne_slope (ht : IsOrderedInput n t a) {s : ℝ} (hs : IsResidentChangeTime n t a s)
    {j : ℕ} (hj : j ≤ n) (hh : 0 < height n t a j s) :
    leftSlope n t a j s ≠ slope n t a j s := by
  have hpos : 0 < s := by
    by_contra h
    exact not_isResidentChangeTime_of_nonpos ht (not_lt.1 h) hs
  have hch := (isResidentChangeTime_iff ht hpos).1 hs
  have hI := inv_state ht (stateIndex n t a s)
  have hal : (state n t a (stateIndex n t a s)).Alive j := by
    by_contra h
    have := hI.other j h
    simp only [height, this.1, this.2, zero_mul, add_zero] at hh
    exact lt_irrefl 0 hh
  have hr : slope n t a j s = (line t a j).b - envSlope (line t a) n s := by
    rw [slope, hI.alive_slope j hal, envSlope_at_state ht hpos.le]
  rw [leftSlope_of_height_pos ht hpos hj hh, hr]
  intro h
  linarith

-- The number of kinks counts the trajectories at a positive height at the resident change times.
theorem kinkCount_eq (ht : IsOrderedInput n t a) :
    kinkCount n t a = ∑ᶠ (s : ℝ) (_ : IsResidentChangeTime n t a s),
      ((range (n + 1)).filter fun i => 0 < height n t a i s).card := by
  unfold kinkCount
  refine finsum_congr fun s => finsum_congr fun hs => ?_
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  exact ⟨fun h => h.1, fun h => ⟨h, leftSlope_ne_slope ht hs
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) h⟩⟩

open scoped Classical in
/-- **Line-envelope representation of interacting trajectories.** Let the input $t, a$ of size $n$
be ordered, let $\ell_i$ be its continued lines and $\ell^r$ their upper envelope $\ell^r_n$, with
right slope $\sigma$ and left slope $\sigma^-$ (the largest and the smallest slope of the lines on
$\ell^r$), and let $b_i$ be the birth time of $i$. Then:

* for $i \le n$ and $s \ge 0$: $h_i(s) = 0$ if $s < b_i$; $h_i(s) = 0$ if
  $\ell_i(e) - \ell^r(e) + 1 \le 0$ for some $e$ with $b_i < e \le s$; and
  $h_i(s) = \ell_i(s) - \ell^r(s) + 1$ otherwise;
* $s$ is a resident change time if and only if $s > 0$ and $\sigma^-(s) < \sigma(s)$;
* $f(s) = \sigma(s)$ for every $s \ge 0$;
* for $s > 0$, $\varrho(s)$ is the least index among the lines on $\ell^r$ at $s$ with the largest
  slope (derived here);
* at every $s$, $\ell^r$ has the right derivative $\sigma(s)$ and the left derivative $\sigma^-(s)$
  (derived here).

The first three clauses are stated in the source for non-degenerate inputs; here they hold for every
ordered input (derived here).

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Lemma 2.7; numbering of arXiv:2502.11561v4 (the version read). -/
theorem continuedLines_representation (ht : IsOrderedInput n t a) :
    (∀ i ≤ n, ∀ s, 0 ≤ s → height n t a i s =
      if s < birth t i then 0
      else if ∃ e ∈ Ioc (birth t i) s, (line t a i).eval e - env (line t a) n e + 1 ≤ 0 then 0
      else (line t a i).eval s - env (line t a) n s + 1) ∧
    (∀ s, IsResidentChangeTime n t a s ↔
      0 < s ∧ envLeftSlope (line t a) n s < envSlope (line t a) n s) ∧
    (∀ s, 0 ≤ s → residentFitness n t a s = envSlope (line t a) n s) ∧
    (∀ s, 0 < s → residentType n t a s = topIndex (line t a) n s) ∧
    (∀ s, HasDerivWithinAt (env (line t a) n) (envSlope (line t a) n s) (Ici s) s ∧
      HasDerivWithinAt (env (line t a) n) (envLeftSlope (line t a) n s) (Iic s) s) := by
  refine ⟨fun i hi s hs => height_eq_page ht hi hs, fun s => ?_,
    fun s hs => residentFitness_eq ht hs, fun s hs => residentType_eq_topIndex ht hs,
    fun s => ⟨hasDerivWithinAt_env_Ici _ _ _, hasDerivWithinAt_env_Iic _ _ _⟩⟩
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨fun h => absurd h (not_isResidentChangeTime_of_nonpos ht hs),
      fun h => absurd h.1 (not_lt.2 hs)⟩
  · rw [isResidentChangeTime_iff ht hs]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩

end Domains.Biology.PopulationGenetics.InteractingTrajectories
