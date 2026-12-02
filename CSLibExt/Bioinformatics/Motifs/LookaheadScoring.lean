/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.GoodWord
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import Cslib.Algorithms.Lean.TimeM

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Motifs.PWM.Lookahead

open Finset Cslib.Algorithms.Lean GoodWord

variable {α : Type*} {m : ℕ}

/-- **Prefix score of a word under a PSSM.** For a PSSM `M` of length `m`, a word
`w = w₀ ⋯ w_{m-1}` and a depth `d ∈ [0, m - 1]`, the prefix score of depth `d` is
`pfxsc_d(w, M) = ∑_{h = 0}^{d} M(h, w_h)`. -/
def prefixScore (M : Fin m → α → ℝ) (w : Fin m → α) (d : Fin m) : ℝ :=
  ∑ h with h ≤ d, M h (w h)

variable [Fintype α] [Nonempty α]

/-- **Intermediate threshold of a PSSM search.** For a PSSM `M` of length `m` over a finite
nonempty alphabet, a score threshold `th` and a depth `d ∈ [0, m - 1]`, the intermediate
threshold is `th_d = th - σ_d`, where `σ_d = ∑_{h = d + 1}^{m - 1} max_a M(h, a)` is the sum of
the column maxima of the positions after `d` (`best M (remaining d.succ)`). -/
noncomputable def intermediateThreshold (M : Fin m → α → ℝ) (th : ℝ) (d : Fin m) : ℝ :=
  th - best M (remaining d.succ)

omit [Fintype α] [Nonempty α] in
private lemma filter_not_le_eq_remaining (d : Fin m) :
    (univ.filter fun h : Fin m => ¬h ≤ d) = remaining d.succ := by
  ext h
  simp only [mem_filter, mem_univ, true_and, remaining, Fin.val_succ, not_le, Fin.lt_def]
  omega

omit [Fintype α] [Nonempty α] in
private lemma score_eq_prefixScore_add (M : Fin m → α → ℝ) (w : Fin m → α) (d : Fin m) :
    score M w = prefixScore M w d + ∑ h ∈ remaining d.succ, M h (w h) := by
  rw [score, prefixScore, ← filter_not_le_eq_remaining, sum_filter_add_sum_filter_not]

private lemma sum_remaining_le_best (M : Fin m → α → ℝ) (w : Fin m → α) (d : Fin m) :
    ∑ h ∈ remaining d.succ, M h (w h) ≤ best M (remaining d.succ) :=
  sum_le_sum fun h _ => le_sup' (M h) (mem_univ (w h))

-- The last depth `m - 1`, after which no position is left.
private def lastDepth (m : ℕ) [NeZero m] : Fin m := ⟨m - 1, by have := NeZero.pos m; omega⟩

omit [Fintype α] [Nonempty α] in
private lemma remaining_lastDepth [NeZero m] : remaining (lastDepth m).succ = ∅ := by
  ext h
  have := h.isLt
  simp [remaining, lastDepth]
  omega

omit [Fintype α] [Nonempty α] in
private lemma prefixScore_lastDepth [NeZero m] (M : Fin m → α → ℝ) (w : Fin m → α) :
    prefixScore M w (lastDepth m) = score M w := by
  rw [prefixScore, score]
  refine sum_congr (Finset.ext fun h => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, iff_true, lastDepth, Fin.le_def]
  have := h.isLt
  omega

/-- Lemma 1 of Beckstette et al. -/
private theorem forall_intermediateThreshold_le_iff [NeZero m] (M : Fin m → α → ℝ) (th : ℝ)
    (w : Fin m → α) :
    (∀ d, intermediateThreshold M th d ≤ prefixScore M w d) ↔ th ≤ score M w := by
  constructor
  · intro h
    have hd := h (lastDepth m)
    rwa [intermediateThreshold, remaining_lastDepth, best, sum_empty, sub_zero,
      prefixScore_lastDepth] at hd
  · intro h d
    have h1 := score_eq_prefixScore_add M w d
    have h2 := sum_remaining_le_best M w d
    rw [intermediateThreshold]
    linarith

/-! ## Lookahead scanning of a window -/

-- Scanning `d, d + 1, …`: the first depth whose prefix score misses its intermediate threshold,
-- or `m` if there is none.
noncomputable def passDepthFrom (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) (d : ℕ) :
    ℕ :=
  if h : d < m then
    if intermediateThreshold M th ⟨d, h⟩ ≤ prefixScore M w ⟨d, h⟩ then
      passDepthFrom M th w (d + 1)
    else d
  else d
termination_by m - d

-- The number of leading depths `0, 1, …` whose prefix scores meet their intermediate
-- thresholds: the first depth that misses, or `m` if none does.
noncomputable def passDepth (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) : ℕ :=
  passDepthFrom M th w 0

private lemma passDepthFrom_spec (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) (d : ℕ)
    (hd : d ≤ m) :
    d ≤ passDepthFrom M th w d ∧ passDepthFrom M th w d ≤ m ∧
      (∀ e : Fin m, d ≤ e.val → e.val < passDepthFrom M th w d →
        intermediateThreshold M th e ≤ prefixScore M w e) ∧
      ∀ h : passDepthFrom M th w d < m,
        ¬intermediateThreshold M th ⟨_, h⟩ ≤ prefixScore M w ⟨_, h⟩ := by
  fun_induction passDepthFrom M th w d with
  | case1 d h hpass ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨by omega, h2, fun e he1 he2 => ?_, h4⟩
    rcases Nat.lt_or_ge d e.val with hlt | hle
    · exact h3 e hlt he2
    · have : e = ⟨d, h⟩ := Fin.ext (by simp only; omega)
      exact this ▸ hpass
  | case2 d h hpass =>
    exact ⟨le_rfl, h.le, fun e he1 he2 => absurd he2 (by omega), fun _ => hpass⟩
  | case3 d h =>
    exact ⟨le_rfl, hd, fun e he1 he2 => absurd he2 (by omega), fun h' => absurd h' h⟩

private lemma passDepth_le (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) :
    passDepth M th w ≤ m :=
  (passDepthFrom_spec M th w 0 (Nat.zero_le m)).2.1

private lemma le_prefixScore_of_lt_passDepth {M : Fin m → α → ℝ} {th : ℝ} {w : Fin m → α}
    (e : Fin m) (he : e.val < passDepth M th w) :
    intermediateThreshold M th e ≤ prefixScore M w e :=
  (passDepthFrom_spec M th w 0 (Nat.zero_le m)).2.2.1 e (Nat.zero_le _) he

private lemma not_le_prefixScore_passDepth {M : Fin m → α → ℝ} {th : ℝ} {w : Fin m → α}
    (h : passDepth M th w < m) :
    ¬intermediateThreshold M th ⟨_, h⟩ ≤ prefixScore M w ⟨_, h⟩ :=
  (passDepthFrom_spec M th w 0 (Nat.zero_le m)).2.2.2 h

private lemma passDepth_eq_iff [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) :
    passDepth M th w = m ↔ th ≤ score M w := by
  rw [← forall_intermediateThreshold_le_iff]
  constructor
  · intro h e
    exact le_prefixScore_of_lt_passDepth e (h.symm ▸ e.isLt)
  · intro h
    by_contra hne
    exact not_le_prefixScore_passDepth (lt_of_le_of_ne (passDepth_le M th w) hne) (h _)

-- The running sum `∑_{h < d} M(h, w_h)` of the first `d` positions.
private def runningScore (M : Fin m → α → ℝ) (w : Fin m → α) (d : ℕ) : ℝ :=
  ∑ h with h.val < d, M h (w h)

omit [Fintype α] [Nonempty α] in
private lemma runningScore_zero (M : Fin m → α → ℝ) (w : Fin m → α) : runningScore M w 0 = 0 := by
  simp [runningScore]

omit [Fintype α] [Nonempty α] in
private lemma runningScore_succ (M : Fin m → α → ℝ) (w : Fin m → α) {d : ℕ} (hd : d < m) :
    runningScore M w (d + 1) = runningScore M w d + M ⟨d, hd⟩ (w ⟨d, hd⟩) := by
  have hset : (univ.filter fun h : Fin m => h.val < d + 1) =
      insert ⟨d, hd⟩ (univ.filter fun h : Fin m => h.val < d) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [runningScore, hset, sum_insert (by simp), add_comm]
  rfl

omit [Fintype α] [Nonempty α] in
private lemma prefixScore_eq_runningScore (M : Fin m → α → ℝ) (w : Fin m → α) {d : ℕ}
    (hd : d < m) : prefixScore M w ⟨d, hd⟩ = runningScore M w (d + 1) := by
  rw [prefixScore, runningScore]
  refine sum_congr (Finset.ext fun h => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, Fin.le_def]
  omega

-- The lookahead scan of a window from depth `d` with running score `acc`: one unit of cost per
-- evaluated position (a matrix lookup, an addition and a comparison), stopping at the first
-- position whose prefix score misses its intermediate threshold; it returns that depth, or `m`.
noncomputable def scanFrom (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) (d : ℕ) (acc : ℝ) :
    TimeM ℕ ℕ :=
  if h : d < m then
    TimeM.tick 1 >>= fun _ =>
      if intermediateThreshold M th ⟨d, h⟩ ≤ acc + M ⟨d, h⟩ (w ⟨d, h⟩) then
        scanFrom M th w (d + 1) (acc + M ⟨d, h⟩ (w ⟨d, h⟩))
      else pure d
  else pure d
termination_by m - d

private lemma scanFrom_spec (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) :
    ∀ k d, m - d = k → d ≤ m →
      (scanFrom M th w d (runningScore M w d)).ret = passDepthFrom M th w d ∧
        (scanFrom M th w d (runningScore M w d)).time =
          min m (passDepthFrom M th w d + 1) - d := by
  intro k
  induction k with
  | zero =>
    intro d hk hd
    have hdm : d = m := by omega
    subst hdm
    rw [scanFrom, passDepthFrom]
    simp
  | succ k ih =>
    intro d hk hd
    have hdm : d < m := by omega
    have hspec := passDepthFrom_spec M th w (d + 1) hdm
    rw [scanFrom, passDepthFrom]
    simp only [hdm, ↓reduceDIte]
    rw [← runningScore_succ M w hdm, prefixScore_eq_runningScore M w hdm]
    split_ifs with hpass
    · obtain ⟨h1, h2⟩ := ih (d + 1) (by omega) hdm
      refine ⟨by simpa using h1, ?_⟩
      simp only [TimeM.time_bind, TimeM.time_tick]
      rw [h2]
      omega
    · refine ⟨by simp, ?_⟩
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega

-- The lookahead scan of a window from depth `0`.
noncomputable def lookaheadScan (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) : TimeM ℕ ℕ :=
  scanFrom M th w 0 0

private lemma lookaheadScan_ret (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) :
    (lookaheadScan M th w).ret = passDepth M th w := by
  have := (scanFrom_spec M th w (m - 0) 0 rfl (Nat.zero_le m)).1
  rwa [runningScore_zero] at this

private lemma lookaheadScan_time (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α) :
    (lookaheadScan M th w).time = min m (passDepth M th w + 1) := by
  have := (scanFrom_spec M th w (m - 0) 0 rfl (Nat.zero_le m)).2
  rwa [runningScore_zero, Nat.sub_zero] at this

/-! ## Windows of a text and LAsearch -/

omit [Fintype α] [Nonempty α] in
-- The window `S[j..j+m-1]` of a text `S` at a position `j ∈ [0, |S| - m]`.
def textWindow (S : List α) (j : Fin (S.length + 1 - m)) : Fin m → α :=
  fun h => S[j.val + h.val]'(by have := j.isLt; have := h.isLt; omega)

omit [Fintype α] [Nonempty α] in
-- `p` is a match position of `M` on `S` at threshold `th`: `p ∈ [0, |S| - m]` and the window at
-- `p` scores at least `th`.
def IsMatch (M : Fin m → α → ℝ) (th : ℝ) (S : List α) (p : ℕ) : Prop :=
  ∃ j : Fin (S.length + 1 - m), j.val = p ∧ th ≤ score M (textWindow S j)

omit [Fintype α] [Nonempty α] in
noncomputable instance (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    DecidablePred (IsMatch M th S) := fun p => by unfold IsMatch; infer_instance

omit [Fintype α] [Nonempty α] in
-- The increasing list of the match positions.
noncomputable def matchList (M : Fin m → α → ℝ) (th : ℝ) (S : List α) : List ℕ :=
  (List.range (S.length + 1 - m)).filter fun p => decide (IsMatch M th S p)

-- LAsearch over a list of positions.
noncomputable def laSearchOn (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    List (Fin (S.length + 1 - m)) → TimeM ℕ (List ℕ)
  | [] => pure []
  | j :: js => do
    let k ← lookaheadScan M th (textWindow S j)
    let r ← laSearchOn M th S js
    pure (if k = m then j.val :: r else r)

/-- **LAsearch for a PSSM.** For a PSSM `M` of length `m`, a threshold `th` and a text `S`,
LAsearch runs the lookahead scan on the window `S[j..j+m-1]` at each position
`j = 0, 1, …, |S| - m` in turn and reports `j` when the scan evaluates all `m` positions
without a miss. The lookahead scan of a window evaluates its positions `d = 0, 1, …` in order,
each at one unit of cost (a matrix lookup, an addition and a comparison), and stops after the
first position `d` with `pfxsc_d < th_d`. LAsearch returns the reported positions in increasing
order, with cost the total number of positions evaluated. -/
noncomputable def laSearch (M : Fin m → α → ℝ) (th : ℝ) (S : List α) : TimeM ℕ (List ℕ) :=
  laSearchOn M th S (List.finRange (S.length + 1 - m))

private lemma laSearchOn_ret (M : Fin m → α → ℝ) (th : ℝ) (S : List α)
    (js : List (Fin (S.length + 1 - m))) :
    (laSearchOn M th S js).ret =
      (js.filter fun j => decide (passDepth M th (textWindow S j) = m)).map Fin.val := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [laSearchOn, TimeM.ret_bind, TimeM.ret_pure, lookaheadScan_ret, ih,
      List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all

private lemma laSearchOn_time (M : Fin m → α → ℝ) (th : ℝ) (S : List α)
    (js : List (Fin (S.length + 1 - m))) :
    (laSearchOn M th S js).time =
      (js.map fun j => min m (passDepth M th (textWindow S j) + 1)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [laSearchOn, TimeM.time_bind, TimeM.time_pure, lookaheadScan_time,
      ih, List.map_cons, List.sum_cons, add_zero]

omit [Fintype α] [Nonempty α] in
private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp

private lemma laSearch_ret [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    (laSearch M th S).ret = matchList M th S := by
  rw [laSearch, laSearchOn_ret, matchList, ← map_val_finRange, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp_apply, passDepth_eq_iff, IsMatch, decide_eq_decide]
  exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨j', hj', h⟩ => (Fin.ext hj') ▸ h⟩

private lemma laSearch_time (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    (laSearch M th S).time =
      ∑ j : Fin (S.length + 1 - m), min m (passDepth M th (textWindow S j) + 1) := by
  rw [laSearch, laSearchOn_time, Fin.sum_univ_def]

private lemma isMatch_iff [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) (S : List α) (p : ℕ) :
    IsMatch M th S p ↔
      ∃ hp : p < S.length + 1 - m, passDepth M th (textWindow S ⟨p, hp⟩) = m := by
  constructor
  · rintro ⟨j, rfl, h⟩
    exact ⟨j.isLt, (passDepth_eq_iff M th _).2 h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨p, hp⟩, rfl, (passDepth_eq_iff M th _).1 h⟩

/-! ## Enhanced suffix arrays and ESAsearch -/

open Cslib.Algorithms.Lean.SuffixArray

section ESA

variable [LinearOrder α]

omit [Fintype α] [Nonempty α] in
-- The LCP table of the enhanced suffix array, indexed as in the source: `lcp[0] = 0` and, for a
-- rank `0 < i < |S|`, `lcp[i]` is the longest-common-prefix length of the suffixes at ranks
-- `i - 1` and `i` of the suffix array.
def esaLcp (S : List α) (i : ℕ) : ℕ := if i = 0 then 0 else (lcpArray S).getD (i - 1) 0

omit [Fintype α] [Nonempty α] in
-- The first rank `j' ≥ j` below `|S|` with `lcp[j'] < lcp[i]`, or `|S|`.
def skipSearch (S : List α) (i j : ℕ) : ℕ :=
  if j < S.length then
    if esaLcp S j < esaLcp S i then j else skipSearch S i (j + 1)
  else S.length
termination_by S.length - j

omit [Fintype α] [Nonempty α] in
/-- **Skip table of an enhanced suffix array.** For a text `S` of length `n` and a rank `i` of
its suffix array, `skp[i]` is the first rank `j` with `i < j < n` and `lcp[j] < lcp[i]`, or `n`
if there is none; here `lcp[0] = 0` and, for `0 < j < n`, `lcp[j]` is the length of the longest
common prefix of the suffixes of `S` at ranks `j - 1` and `j` of the suffix array (an entry of
`lcpArray S`). -/
def skipTable (S : List α) (i : ℕ) : ℕ := skipSearch S i (i + 1)

omit [Fintype α] [Nonempty α] in
private lemma skipSearch_spec (S : List α) (i j : ℕ) :
    skipSearch S i j ≤ S.length ∧ (j < S.length → j ≤ skipSearch S i j) ∧
      ∀ r, j ≤ r → r < skipSearch S i j → esaLcp S i ≤ esaLcp S r := by
  fun_induction skipSearch S i j with
  | case1 j hj hlt => exact ⟨hj.le, fun _ => le_rfl, fun r h1 h2 => absurd h2 (by omega)⟩
  | case2 j hj hlt ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, fun _ => ?_, fun r hr1 hr2 => ?_⟩
    · rcases Nat.lt_or_ge (j + 1) S.length with h | h
      · exact (h2 h).trans' (Nat.le_succ j)
      · unfold skipSearch; simp only [show ¬j + 1 < S.length by omega, ↓reduceIte]; omega
    · rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
      · exact not_lt.1 hlt
      · exact h3 r hr hr2
  | case3 j hj => exact ⟨le_rfl, fun h => absurd h hj, fun r h1 h2 => absurd h2 (by omega)⟩

omit [Fintype α] [Nonempty α] in
private lemma lt_skipTable {S : List α} {j : ℕ} (hj : j < S.length) : j < skipTable S j := by
  obtain ⟨h1, h2, -⟩ := skipSearch_spec S j (j + 1)
  rcases Nat.lt_or_ge (j + 1) S.length with h | h
  · exact h2 h
  · unfold skipTable skipSearch; simp only [show ¬j + 1 < S.length by omega, ↓reduceIte]; omega

omit [Fintype α] [Nonempty α] in
-- From rank `j`, follow the skip table while the current rank `j < |S|` has `L ≤ lcp[j]`.
def skipChain (S : List α) (L j : ℕ) : ℕ :=
  if _h : j < S.length ∧ L ≤ esaLcp S j then skipChain S L (skipTable S j) else j
termination_by S.length - j
decreasing_by have := lt_skipTable _h.1; omega

omit [Fintype α] [Nonempty α] in
private lemma skipChain_spec (S : List α) (L j : ℕ) :
    j ≤ skipChain S L j ∧ (j ≤ S.length → skipChain S L j ≤ S.length) ∧
      (∀ r, j ≤ r → r < skipChain S L j → r < S.length ∧ L ≤ esaLcp S r) ∧
      (skipChain S L j < S.length → esaLcp S (skipChain S L j) < L) := by
  fun_induction skipChain S L j with
  | case1 j h ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hlt := lt_skipTable h.1
    obtain ⟨hs1, -, hs3⟩ := skipSearch_spec S j (j + 1)
    refine ⟨by omega, fun _ => h2 hs1, fun r hr1 hr2 => ?_, h4⟩
    rcases Nat.lt_or_ge r (skipTable S j) with hr | hr
    · refine ⟨by unfold skipTable at hr; omega, ?_⟩
      rcases Nat.eq_or_lt_of_le hr1 with rfl | hr'
      · exact h.2
      · exact h.2.trans (hs3 r hr' hr)
    · exact h3 r hr hr2
  | case2 j h =>
    refine ⟨le_rfl, id, fun r h1 h2 => absurd h2 (by omega), fun hj => ?_⟩
    simp only [not_and, not_le] at h
    exact h hj

omit [Fintype α] [Nonempty α] in
private lemma getD_adjLcp (S : List α) :
    ∀ (l : List ℕ) (t : ℕ) (ht : t + 1 < l.length),
      (adjLcp S l).getD t 0 = lcp (suffix S l[t]) (suffix S l[t + 1])
  | [], t, ht => by simp at ht
  | [_], t, ht => by simp at ht
  | i :: j :: rest, 0, _ => by simp [adjLcp]
  | i :: j :: rest, t + 1, ht => by
    simp only [adjLcp, List.getD_cons_succ, List.getElem_cons_succ]
    exact getD_adjLcp S (j :: rest) t (by simpa using ht)

omit [Fintype α] [Nonempty α] in
private lemma esaLcp_eq (S : List α) {r : ℕ} (hr0 : 0 < r) (hr : r < S.length) :
    esaLcp S r = lcp (suffix S ((suffixArray S)[r - 1]'(by simp; omega)))
      (suffix S ((suffixArray S)[r]'(by simpa using hr))) := by
  rw [esaLcp, lcpArray, getD_adjLcp S _ (r - 1) (by simp; omega)]
  simp only [show r ≠ 0 by omega, ↓reduceIte]
  congr 3
  omega

omit [Fintype α] [Nonempty α] in
private lemma cons_le_cons {a b : α} {x y : List α} (h : a :: x ≤ b :: y) :
    a < b ∨ a = b ∧ x ≤ y := by
  rcases le_iff_lt_or_eq.1 h with h | h
  · change List.Lex (· < ·) (a :: x) (b :: y) at h
    cases h with
    | cons h => exact Or.inr ⟨rfl, le_of_lt h⟩
    | rel h => exact Or.inl h
  · injection h with h1 h2
    exact Or.inr ⟨h1, h2.le⟩

omit [Fintype α] [Nonempty α] in
private lemma not_cons_le_nil (a : α) (x : List α) : ¬a :: x ≤ [] := by
  intro h
  rcases le_iff_lt_or_eq.1 h with h | h
  · change List.Lex (· < ·) (a :: x) [] at h
    cases h
  · exact List.cons_ne_nil a x h

omit [Fintype α] [Nonempty α] in
-- Between two lists that share their first `L` letters, every list in lexicographic order
-- shares them too.
private lemma take_eq_of_le_of_le : ∀ (L : ℕ) {x y z : List α}, x ≤ y → y ≤ z →
    L ≤ x.length → x.take L = z.take L → y.take L = x.take L
  | 0, _, _, _, _, _, _, _ => by simp
  | L + 1, x, y, z, hxy, hyz, hx, htake => by
    obtain ⟨a, x', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < x.length)
    cases z with
    | nil => simp at htake
    | cons c z' =>
      simp only [List.take_succ_cons, List.cons.injEq] at htake
      obtain ⟨rfl, htake⟩ := htake
      cases y with
      | nil => exact absurd hxy (not_cons_le_nil a x')
      | cons b y' =>
        rcases cons_le_cons hxy with hab | ⟨rfl, hxy'⟩
        · rcases cons_le_cons hyz with hba | ⟨rfl, -⟩
          · exact absurd (hab.trans hba) (lt_irrefl _)
          · exact absurd hab (lt_irrefl _)
        · rcases cons_le_cons hyz with hba | ⟨-, hyz'⟩
          · exact absurd hba (lt_irrefl _)
          · simp only [List.take_succ_cons,
              take_eq_of_le_of_le L hxy' hyz' (by simpa using hx) htake]

omit [Fintype α] [Nonempty α] [LinearOrder α] in
private lemma length_le_of_take_eq {L : ℕ} {x y : List α} (hL : L ≤ x.length)
    (h : y.take L = x.take L) : L ≤ y.length := by
  have := congrArg List.length h
  simp only [List.length_take] at this
  omega

omit [Fintype α] [Nonempty α] in
-- Along a run of ranks whose LCP entries are at least `L`, the suffixes share their first `L`
-- letters with the suffix at the start of the run.
private lemma take_suffix_eq (S : List α) {i L : ℕ} (hi : i < S.length)
    (hL : L ≤ (suffix S ((suffixArray S)[i]'(by simpa using hi))).length) :
    ∀ r (hr : r < S.length), i ≤ r → (∀ r', i < r' → r' ≤ r → L ≤ esaLcp S r') →
      (suffix S ((suffixArray S)[r]'(by simpa using hr))).take L =
        (suffix S ((suffixArray S)[i]'(by simpa using hi))).take L := by
  intro r
  induction r with
  | zero =>
    intro hr hir _
    obtain rfl : i = 0 := by omega
    rfl
  | succ r ih =>
    intro hr hir hrun
    rcases Nat.eq_or_lt_of_le hir with rfl | hlt
    · rfl
    · have hprev := ih (by omega) (by omega) fun r' h1 h2 => hrun r' h1 (by omega)
      have hlcp := hrun (r + 1) hlt le_rfl
      rw [esaLcp_eq S (by omega) hr, le_lcp_iff] at hlcp
      simp only [Nat.add_sub_cancel] at hlcp
      rw [← hlcp.2.symm.trans hprev]

omit [Fintype α] [Nonempty α] in
-- `List.filter` skips a stretch of entries that all fail the test.
private lemma filter_drop_eq {β : Type*} (l : List β) (P : β → Bool) {i J : ℕ} (hiJ : i ≤ J)
    (hP : ∀ r (hr : r < l.length), i ≤ r → r < J → P l[r] = false) :
    (l.drop i).filter P = (l.drop J).filter P := by
  induction J, hiJ using Nat.le_induction with
  | base => rfl
  | succ J hiJ ih =>
    rw [ih fun r hr h1 h2 => hP r hr h1 (by omega)]
    rcases Nat.lt_or_ge J l.length with hJ | hJ
    · rw [List.drop_eq_getElem_cons hJ,
        List.filter_cons_of_neg (by simp [hP J hJ hiJ (Nat.lt_succ_self J)])]
    · rw [List.drop_eq_nil_of_le hJ, List.drop_eq_nil_of_le (by omega)]

omit [Fintype α] [Nonempty α] [LinearOrder α] in
-- Prefix scores depend only on the letters up to their depth.
private lemma prefixScore_congr (M : Fin m → α → ℝ) {w w' : Fin m → α} (d : Fin m)
    (h : ∀ e ≤ d, w e = w' e) : prefixScore M w d = prefixScore M w' d :=
  sum_congr rfl fun e he => by rw [h e (mem_filter.1 he).2]

-- ESAsearch from rank `i` of the suffix array.
noncomputable def esaSearchFrom (M : Fin m → α → ℝ) (th : ℝ) (S : List α) (i : ℕ) : List ℕ :=
  if hi : i < S.length then
    if hp : (suffixArray S)[i]'(by simpa using hi) < S.length + 1 - m then
      if passDepth M th (textWindow S ⟨_, hp⟩) = m then
        (suffixArray S)[i]'(by simpa using hi) :: esaSearchFrom M th S (i + 1)
      else esaSearchFrom M th S (skipChain S (passDepth M th (textWindow S ⟨_, hp⟩) + 1) (i + 1))
    else esaSearchFrom M th S (i + 1)
  else []
termination_by S.length - i
decreasing_by
  all_goals first
    | omega
    | (have := (skipChain_spec S (passDepth M th (textWindow S ⟨_, hp⟩) + 1) (i + 1)).1; omega)

/-- **ESAsearch for a PSSM.** For a PSSM `M` of length `m`, a threshold `th` and a text `S` of
length `n` over a linearly ordered alphabet, ESAsearch visits the ranks of the suffix array of
`S` (the starting positions of the nonempty suffixes, in lexicographic order of the suffixes),
starting at rank `0`. At a rank `i` whose suffix starts at a position `p ≤ n - m`, it computes
the first depth `k` whose prefix score of the window `S[p..p+m-1]` misses its intermediate
threshold, or `k = m` if none does: if `k = m` it reports `p` and goes on at rank `i + 1`;
otherwise it goes on at the rank reached from `i + 1` by replacing the current rank `j` with
`skp[j]` while `j < n` and `lcp[j] ≥ k + 1`, which skips the following suffixes that share
their first `k + 1` letters with this one. At a rank whose suffix starts after `n - m` it goes
on at rank `i + 1`. Here `skp` is the skip table and `lcp[0] = 0` and `lcp[j]`, for `0 < j < n`,
is the length of the longest common prefix of the suffixes at ranks `j - 1` and `j`. ESAsearch
returns the reported positions in the order found. -/
noncomputable def esaSearch (M : Fin m → α → ℝ) (th : ℝ) (S : List α) : List ℕ :=
  esaSearchFrom M th S 0

omit [Fintype α] [Nonempty α] [LinearOrder α] in
private lemma textWindow_eq_of_take_eq (S : List α) {p p' L : ℕ}
    (hp : p < S.length + 1 - m) (hp' : p' < S.length + 1 - m)
    (h : (suffix S p').take L = (suffix S p).take L) (e : Fin m) (he : e.val < L) :
    textWindow S ⟨p', hp'⟩ e = textWindow S ⟨p, hp⟩ e := by
  have h1 : ((suffix S p').take L)[e.val]? = ((suffix S p).take L)[e.val]? := by rw [h]
  simp only [suffix, List.getElem?_take, he, ↓reduceIte, List.getElem?_drop] at h1
  have hlt1 : p' + e.val < S.length := by have := e.isLt; omega
  have hlt2 : p + e.val < S.length := by have := e.isLt; omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.some_inj] at h1
  exact h1

private lemma esaSearchFrom_eq [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    ∀ k i, S.length - i = k →
      esaSearchFrom M th S i =
        ((suffixArray S).drop i).filter fun p => decide (IsMatch M th S p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hk
  rw [esaSearchFrom]
  split_ifs with hi hp hpass
  · rw [List.drop_eq_getElem_cons (by simpa using hi),
      List.filter_cons_of_pos (by simpa using (isMatch_iff M th S _).2 ⟨hp, hpass⟩),
      ih (S.length - (i + 1)) (by omega) (i + 1) rfl]
  · set k' := passDepth M th (textWindow S ⟨_, hp⟩) with hk'
    have hk'm : k' < m := lt_of_le_of_ne (passDepth_le M th _) hpass
    obtain ⟨hJ1, hJ2, hJ3, -⟩ := skipChain_spec S (k' + 1) (i + 1)
    have hJn := hJ2 (by omega)
    rw [ih (S.length - skipChain S (k' + 1) (i + 1)) (by omega) _ rfl]
    refine (filter_drop_eq _ _ (by omega) fun r hr hir hrJ => ?_).symm
    simp only [decide_eq_false_iff_not, isMatch_iff, not_exists]
    intro hr' hpass'
    rcases Nat.eq_or_lt_of_le hir with rfl | hlt
    · exact hpass hpass'
    · have hlen : k' + 1 ≤ (suffix S ((suffixArray S)[i]'(by simpa using hi))).length := by
        simp only [suffix_length]; omega
      have htake := take_suffix_eq S hi hlen r (by simpa using hr) hir
        fun r' h1 h2 => (hJ3 r' (by omega) (by omega)).2
      have hfail := not_le_prefixScore_passDepth (M := M) (th := th)
        (w := textWindow S ⟨_, hp⟩) hk'm
      apply hfail
      have hpassr := le_prefixScore_of_lt_passDepth (M := M) (th := th)
        (w := textWindow S ⟨_, hr'⟩) ⟨k', hk'm⟩ (by rw [hpass']; exact hk'm)
      rwa [prefixScore_congr M ⟨k', hk'm⟩ fun e he =>
        textWindow_eq_of_take_eq S hp hr' htake e (by rw [Fin.le_def] at he; simp at he; omega)]
        at hpassr
  · rw [List.drop_eq_getElem_cons (by simpa using hi),
      List.filter_cons_of_neg (by simpa [isMatch_iff] using fun h => absurd h hp),
      ih (S.length - (i + 1)) (by omega) (i + 1) rfl]
  · rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl

private lemma esaSearch_eq [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) (S : List α) :
    esaSearch M th S = (suffixArray S).filter fun p => decide (IsMatch M th S p) := by
  rw [esaSearch, esaSearchFrom_eq M th S _ 0 rfl, List.drop_zero]

private lemma getD_eq_getElem' (l : List ℕ) {r : ℕ} (h : r < l.length) : l.getD r 0 = l[r] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

omit [Fintype α] [Nonempty α] in
-- The ranks `r ≥ i` whose suffixes share the first `L` letters of the suffix at rank `i` are
-- exactly those below the rank that the skip chain reaches from `i + 1`.
private lemma take_suffix_eq_iff (S : List α) {i L : ℕ} (hi : i < S.length)
    (hL : L ≤ (suffix S ((suffixArray S).getD i 0)).length) (r : ℕ) :
    (i ≤ r ∧ r < S.length ∧
        (suffix S ((suffixArray S).getD r 0)).take L = (suffix S ((suffixArray S).getD i 0)).take L) ↔
      (i ≤ r ∧ r < skipChain S L (i + 1)) := by
  have hsa : (suffixArray S).length = S.length := suffixArray_length S
  rw [getD_eq_getElem' (suffixArray S) (r := i) (by omega)] at hL ⊢
  obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := skipChain_spec S L (i + 1)
  have hJn := hJ2 (by omega)
  -- the backward direction, for any rank below the skip chain
  have back : ∀ r, i ≤ r → r < skipChain S L (i + 1) → ∀ hr : r < S.length,
      (suffix S ((suffixArray S)[r]'(by omega))).take L =
        (suffix S ((suffixArray S)[i]'(by omega))).take L := fun r hir hrJ hr =>
    take_suffix_eq S hi hL r hr hir fun r' h1 h2 => (hJ3 r' (by omega) (by omega)).2
  constructor
  · rintro ⟨hir, hr, htake⟩
    refine ⟨hir, ?_⟩
    by_contra hJr
    replace hJr := not_lt.1 hJr
    set J := skipChain S L (i + 1)
    have hJ : J < S.length := by omega
    have hlcp := hJ4 hJ
    rw [esaLcp_eq S (by omega) hJ] at hlcp
    rw [getD_eq_getElem' _ (by omega)] at htake
    have hprev := back (J - 1) (by omega) (by omega) (by omega)
    have hsorted := List.pairwise_iff_getElem.1 (pairwise_suffix_suffixArray S)
    have h1 := hsorted (J - 1) J (by simp; omega) (by simp; omega) (by omega)
    have h2 : suffix S ((suffixArray S)[J]'(by omega)) ≤ suffix S ((suffixArray S)[r]'(by omega)) := by
      rcases Nat.eq_or_lt_of_le hJr with heq | hlt
      · simp only [heq, le_refl]
      · have := hsorted J r (by simp; omega) (by simp; omega) hlt
        simpa only [List.getElem_map] using this
    simp only [List.getElem_map] at h1
    have hmid := take_eq_of_le_of_le L h1 h2 (length_le_of_take_eq hL hprev)
      (hprev.trans htake.symm)
    have : L ≤ lcp (suffix S ((suffixArray S)[J - 1]'(by omega)))
        (suffix S ((suffixArray S)[J]'(by omega))) :=
      le_lcp_iff.2 ⟨le_min (length_le_of_take_eq hL hprev)
        (length_le_of_take_eq hL (hmid.trans hprev)), hmid.symm⟩
    omega
  · rintro ⟨hir, hrJ⟩
    refine ⟨hir, by omega, ?_⟩
    rw [getD_eq_getElem' _ (by omega)]
    exact back r hir hrJ (by omega)

end ESA

end Cslib.Bioinformatics.Motifs.PWM.Lookahead
