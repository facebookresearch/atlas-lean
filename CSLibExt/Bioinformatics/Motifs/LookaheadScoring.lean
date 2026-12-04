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

/-!
# Lookahead scoring for PSSM matching

A position-specific scoring matrix (PSSM) `M : Fin m → α → ℝ` scores a word `w` of length `m`
by `sc(w, M) = ∑_h M(h, w_h)` (`PWM.score`). Lookahead scoring abandons a window as soon as the
positions left cannot lift its prefix score to the threshold: with `σ_d` the sum of the column
maxima after depth `d` (`GoodWord.best M (remaining d.succ)`), the intermediate threshold is
`th_d = th - σ_d`, and a word scores at least `th` exactly when every prefix score
`pfxsc_d(w, M)` reaches `th_d` (Lemma 1 of the source).

## Main definitions

* `prefixScore`, `intermediateThreshold`: `pfxsc_d` and `th_d`.
* `laSearch`: the lookahead scan of every window of a text, in the `TimeM` cost model below.
* `skipTable`, `esaSearch`: the skip table of the enhanced suffix array (`suffixArray`,
  `lcpArray`) and the search that uses it to skip the suffixes sharing a failed prefix.
* `reducedPSSM`: the transformed matrix `M̲(i, b) = max {M(i, a) | Φ(a) = b}` of a surjective
  alphabet map `Φ` (Definition 2 of the source).
* `restrictedDist`, `pValueThreshold`: for an integer matrix, the score distribution computed
  column by column with the partial scores below the intermediate thresholds dropped, and the
  score threshold of a p-value found by stepping the threshold down from `sc_max + 1`.

## Main result

`intermediate_thresholds_pssm_search` collects Lemma 1, the exactness and cost of LAsearch,
the skip-table intervals and the exactness of ESAsearch, Lemma 2 and its exact filter, and the
restricted distribution, the p-value threshold and the invariance of the score distribution
under permuting the positions.

## Cost model

`laSearch` charges one unit for each position it evaluates, that is, one matrix lookup, one
addition and one comparison with an intermediate threshold; list operations and control flow
are free. Its cost is a count of evaluated positions, not a machine running time. No cost is
claimed for the other algorithms.

## Implementation notes

The suffix array here has no sentinel: it sorts the `n` nonempty suffixes of `S`, so rank `i`
ranges over `[0, n - 1]` and a suffix starting after `n - m` has no window. After a window
misses its intermediate threshold at depth `k`, `esaSearch` skips the following ranks with
`lcp ≥ k + 1` by the source's chain of skip-table entries. Unlike the source's ESAsearch, it
scores each visited window from depth `0` rather than reusing the prefix scores that it shares
with the previous suffix, passes over a suffix with fewer than `m` letters without scoring it,
and reports a matching window without skipping the suffixes that share it.
`pValueThreshold` recomputes the restricted distribution for each threshold instead of keeping
the buffers of the source's LazyDistrib.

Not covered: the source's running-time analysis of ESAsearch and its expected-time claims, the
`O(m)` space bound, and the choice of reduced amino-acid alphabets.

## References

* M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software
  for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389,
  <https://doi.org/10.1186/1471-2105-7-389>: Lemma 1 and LAsearch, ESAsearch and the skip table,
  Definition 2 and Lemma 2, and the restricted probability computation and LazyDistrib with the
  permuted matrix.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Bioinformatics.Motifs.PWM.Lookahead

open Finset Cslib.Algorithms.Lean GoodWord

variable {α : Type u} {m : ℕ}

/-- **Prefix score of a word under a PSSM.** For a PSSM `M` of length `m`, a word
`w = w₀ ⋯ w_{m-1}` and a depth `d ∈ [0, m - 1]`, the prefix score of depth `d` is
`pfxsc_d(w, M) = ∑_{h = 0}^{d} M(h, w_h)`.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section
"PSSMs and lookahead scoring: LAsearch", before Lemma 1, <https://doi.org/10.1186/1471-2105-7-389>.
-/
def prefixScore (M : Fin m → α → ℝ) (w : Fin m → α) (d : Fin m) : ℝ :=
  ∑ h with h ≤ d, M h (w h)

variable [Fintype α] [Nonempty α]

/-- **Intermediate threshold of a PSSM search.** For a PSSM `M` of length `m` over a finite
nonempty alphabet, a score threshold `th` and a depth `d ∈ [0, m - 1]`, the intermediate
threshold is `th_d = th - σ_d`, where `σ_d = ∑_{h = d + 1}^{m - 1} max_a M(h, a)` is the sum of
the column maxima of the positions after `d` (`best M (remaining d.succ)`).

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section
"PSSMs and lookahead scoring: LAsearch", before Lemma 1, <https://doi.org/10.1186/1471-2105-7-389>.
-/
noncomputable def intermediateThreshold (M : Fin m → α → ℝ) (th : ℝ) (d : Fin m) : ℝ :=
  th - best M (remaining d.succ)

omit [Fintype α] [Nonempty α] in
private lemma prefixScore_eq_score_take (M : Fin m → α → ℝ) (w : Fin m → α) (d : Fin m) :
    prefixScore M w d =
      score (Fin.take d.succ d.succ.is_le M) (Fin.take d.succ d.succ.is_le w) := by
  rw [prefixScore, score]
  refine (Finset.sum_bij (fun i _ => Fin.castLE d.succ.is_le i) (fun i _ => ?_)
    (fun i _ j _ h => Fin.castLE_injective _ h) (fun h hh => ?_) fun i _ => rfl).symm
  · have := i.isLt
    simp only [Fin.val_succ] at this
    simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castLE]
    omega
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hh
    exact ⟨⟨h.val, by simp only [Fin.val_succ]; omega⟩, mem_univ _, Fin.ext rfl⟩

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
    rw [intermediateThreshold, prefixScore_eq_score_take]
    exact (score_take_mem_Icc M w d.succ ⟨h, le_rfl⟩).1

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
`j ∈ [0, |S| - m]` in increasing order (there is none when `|S| < m`) and reports `j` when
the scan evaluates all `m` positions without a miss. The lookahead scan of a window evaluates
its positions `d = 0, 1, …` in order, each at one unit of cost (a matrix lookup, an addition and
a comparison), and stops after the first position `d` with `pfxsc_d < th_d`. LAsearch returns
the reported positions in increasing order, with cost the total number of positions evaluated.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section
"PSSMs and lookahead scoring: LAsearch", <https://doi.org/10.1186/1471-2105-7-389>. -/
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
`lcpArray S`).

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section
"PSSM searching using enhanced suffix arrays: ESAsearch", table `skp`, adapted to a suffix array
without a sentinel, <https://doi.org/10.1186/1471-2105-7-389>. -/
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
length `n` over a linearly ordered alphabet, ESAsearch visits ranks of the suffix array of `S`
(the starting positions of the nonempty suffixes, in lexicographic order of the suffixes),
from rank `0` until the rank reaches `n`. At a rank `i` whose suffix starts at a position
`p ≤ n - m`, it computes the first depth `k` whose prefix score of the window `S[p..p+m-1]`
misses its intermediate threshold, or `k = m` if none does: if `k = m` it reports `p` and goes
on at rank `i + 1`; otherwise it goes on at the rank reached from `i + 1` by replacing the
current rank `j` with `skp[j]` while `j < n` and `lcp[j] ≥ k + 1`. At a rank whose suffix
starts after `n - m` it goes on at rank `i + 1`. Here `skp` is the skip table, `lcp[0] = 0`,
and `lcp[j]`, for `0 < j < n`, is the length of the longest common prefix of the suffixes at
ranks `j - 1` and `j`. ESAsearch returns the reported positions in the order found.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section
"PSSM searching using enhanced suffix arrays: ESAsearch" and Figures 3–4, adapted: it scores each
visited window from depth `0` and does not skip after a match,
<https://doi.org/10.1186/1471-2105-7-389>. -/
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
        (suffix S ((suffixArray S).getD r 0)).take L =
          (suffix S ((suffixArray S).getD i 0)).take L) ↔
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
    have h2 : suffix S ((suffixArray S)[J]'(by omega)) ≤
        suffix S ((suffixArray S)[r]'(by omega)) := by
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

/-! ## Alphabet reduction -/

section Reduction

variable {β : Type*} [DecidableEq β]

omit [Nonempty α] in
/-- **Alphabet-reduced PSSM.** For a PSSM `M` of length `m` over a finite alphabet `α` and a
surjective alphabet map `Φ : α → β`, the transformed PSSM `M̲ : [0, m - 1] × β → ℝ` is
`M̲(i, b) = max {M(i, a) | Φ(a) = b}`, the maximum over the character class `Φ⁻¹(b)`.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389,
Definition 2, Eq. (3), <https://doi.org/10.1186/1471-2105-7-389>. -/
noncomputable def reducedPSSM (M : Fin m → α → ℝ) (Φ : α → β) (hΦ : Function.Surjective Φ) :
    Fin m → β → ℝ :=
  fun i b => (univ.filter fun a => Φ a = b).sup' ⟨(hΦ b).choose, by simp [(hΦ b).choose_spec]⟩
    (M i)

omit [Nonempty α] in
private lemma score_le_score_reducedPSSM (M : Fin m → α → ℝ) {Φ : α → β}
    (hΦ : Function.Surjective Φ) (w : Fin m → α) :
    score M w ≤ score (reducedPSSM M Φ hΦ) (Φ ∘ w) :=
  sum_le_sum fun i _ => le_sup' (M i) (by simp)

omit [Fintype α] [Nonempty α] [DecidableEq β] in
private lemma textWindow_map (Φ : α → β) (S : List α) (j : Fin (S.length + 1 - m)) :
    textWindow (S.map Φ) ⟨j.val, by simp⟩ = Φ ∘ textWindow S j := by
  funext h
  simp [textWindow]

omit [Nonempty α] in
private lemma isMatch_reducedPSSM {M : Fin m → α → ℝ} {Φ : α → β} (hΦ : Function.Surjective Φ)
    {th : ℝ} {S : List α} {p : ℕ} (h : IsMatch M th S p) :
    IsMatch (reducedPSSM M Φ hΦ) th (S.map Φ) p := by
  obtain ⟨j, rfl, hj⟩ := h
  exact ⟨⟨j.val, by simp⟩, rfl,
    (textWindow_map Φ S j).symm ▸ hj.trans (score_le_score_reducedPSSM M hΦ _)⟩

omit [Nonempty α] in
private lemma filter_matchList_reducedPSSM (M : Fin m → α → ℝ) {Φ : α → β}
    (hΦ : Function.Surjective Φ) (th : ℝ) (S : List α) :
    (matchList (reducedPSSM M Φ hΦ) th (S.map Φ)).filter (fun p => decide (IsMatch M th S p)) =
      matchList M th S := by
  rw [matchList, matchList, List.filter_filter, List.length_map]
  refine List.filter_congr fun p _ => ?_
  by_cases h : IsMatch M th S p
  · simp [h, isMatch_reducedPSSM hΦ h]
  · simp [h]

end Reduction

/-! ## Score thresholds from p-values -/

section Distribution

open MathlibExt.Probability.FiniteDist

-- The real PSSM with the entries of an integer matrix.
abbrev castPSSM (Z : Fin m → α → ℤ) : Fin m → α → ℝ := fun h a => (Z h a : ℝ)

omit [Fintype α] [Nonempty α] in
private lemma prefixScore_cons_zero {m : ℕ} (M : Fin (m + 1) → α → ℝ) (b : α)
    (w : Fin m → α) : prefixScore M (Fin.cons b w : Fin (m + 1) → α) 0 = M 0 b := by
  rw [prefixScore, sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

omit [Fintype α] [Nonempty α] in
private lemma prefixScore_cons_succ {m : ℕ} (M : Fin (m + 1) → α → ℝ) (b : α)
    (w : Fin m → α) (k : Fin m) :
    prefixScore M (Fin.cons b w : Fin (m + 1) → α) k.succ =
      M 0 b + prefixScore (fun i => M i.succ) w k := by
  rw [prefixScore, prefixScore, sum_filter, sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_le_succ_iff]

-- The column recursion that keeps only the partial scores meeting the thresholds `θ`.
private noncomputable def filteredFold (q : α → ℝ) (Z : Fin m → α → ℤ) (θ : Fin m → ℝ)
    (d : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  (List.finRange m).foldl (fun Q k => (scoreStep q Q (Z k)).filter fun u => θ k ≤ u) d

omit [Nonempty α] in
private lemma filteredFold_apply (q : α → ℝ) :
    ∀ {m : ℕ} (Z : Fin m → α → ℤ) (θ : Fin m → ℝ) (d : ℤ →₀ ℝ) (x : ℤ),
      filteredFold q Z θ d x = ∑ w : Fin m → α,
        if ∀ k, θ k ≤ ((x - score Z w : ℤ) : ℝ) + prefixScore (castPSSM Z) w k then
          bgLik q w * d (x - score Z w) else 0
  | 0, Z, θ, d, x => by
    simp [filteredFold, bgLik, score]
  | m + 1, Z, θ, d, x => by
    rw [filteredFold, List.finRange_succ, List.foldl_cons, List.foldl_map]
    have ih := filteredFold_apply q (fun i => Z i.succ) (fun i => θ i.succ)
      ((scoreStep q d (Z 0)).filter fun u => θ 0 ≤ u) x
    rw [filteredFold] at ih
    rw [ih, ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type,
      sum_comm]
    refine sum_congr rfl fun w' _ => ?_
    simp only [Finsupp.filter_apply, scoreStep_apply]
    set s' := score (fun i => Z i.succ) w' with hs'
    have hscore : ∀ b, score Z (Fin.cons b w' : Fin (m + 1) → α) = Z 0 b + s' := fun b => by
      simp [hs', score, Fin.sum_univ_succ]
    have hlik : ∀ b, bgLik q (Fin.cons b w' : Fin (m + 1) → α) = q b * bgLik q w' := fun b => by
      simp [bgLik, Fin.prod_univ_succ]
    have hcond : ∀ b, (∀ k : Fin (m + 1),
        θ k ≤ ((x - score Z (Fin.cons b w' : Fin (m + 1) → α) : ℤ) : ℝ) +
          prefixScore (castPSSM Z) (Fin.cons b w' : Fin (m + 1) → α) k) ↔
        (θ 0 ≤ ((x - s' : ℤ) : ℝ) ∧ ∀ k : Fin m, θ k.succ ≤ ((x - s' : ℤ) : ℝ) +
          prefixScore (castPSSM fun i => Z i.succ) w' k) := fun b => by
      rw [Fin.forall_fin_succ, prefixScore_cons_zero, hscore]
      simp only [prefixScore_cons_succ]
      have e1 : (((x - (Z 0 b + s')) : ℤ) : ℝ) + (Z 0 b : ℝ) = ((x - s' : ℤ) : ℝ) := by
        push_cast; ring
      have e2 : ∀ k, (((x - (Z 0 b + s')) : ℤ) : ℝ) +
          ((Z 0 b : ℝ) + prefixScore (castPSSM fun i => Z i.succ) w' k) =
            ((x - s' : ℤ) : ℝ) + prefixScore (castPSSM fun i => Z i.succ) w' k := fun k => by
        push_cast; ring
      simp only [castPSSM] at e1 e2 ⊢
      simp only [e1, e2]
    rw [sum_congr rfl fun b _ => show (if ∀ k : Fin (m + 1),
        θ k ≤ ((x - score Z ((Fin.consEquiv fun _ : Fin (m + 1) => α) (b, w')) : ℤ) : ℝ) +
          prefixScore (castPSSM Z) ((Fin.consEquiv fun _ : Fin (m + 1) => α) (b, w')) k then
        bgLik q ((Fin.consEquiv fun _ : Fin (m + 1) => α) (b, w')) *
          d (x - score Z ((Fin.consEquiv fun _ : Fin (m + 1) => α) (b, w'))) else 0) =
        if θ 0 ≤ ((x - s' : ℤ) : ℝ) ∧ ∀ k : Fin m, θ k.succ ≤ ((x - s' : ℤ) : ℝ) +
          prefixScore (castPSSM fun i => Z i.succ) w' k then
          bgLik q w' * (q b * d (x - s' - Z 0 b)) else 0 by
      simp only [Fin.consEquiv_apply]
      simp only [hcond b]
      rw [hlik, hscore, show x - (Z 0 b + s') = x - s' - Z 0 b by ring]
      split_ifs <;> ring]
    by_cases hp : ∀ k : Fin m, θ k.succ ≤ ((x - s' : ℤ) : ℝ) +
        prefixScore (castPSSM fun i => Z i.succ) w' k
    · by_cases hq : θ 0 ≤ ((x - s' : ℤ) : ℝ)
      · simp only [hp, hq, implies_true, and_self, ↓reduceIte, mul_sum]
      · simp only [hp, hq, implies_true, false_and, ↓reduceIte, mul_zero, sum_const_zero]
    · simp only [hp, and_false, ↓reduceIte, sum_const_zero]

/-- **Restricted score distribution of an integer PSSM.** For an integer-valued PSSM `Z` of length
`m` over a finite nonempty alphabet, letter weights `q` and an integer threshold `t`, the restricted
column recursion starts from the point mass at score `0` and, for each position `k = 0, …, m - 1`
in turn, replaces the current distribution `Q` by `u ↦ ∑_b q(b) Q(u - Z(k, b))` restricted to the
scores `u ≥ th_k`, the intermediate threshold of `t` at depth `k` for `Z` read as a real PSSM.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389,
sections "Evaluation with dynamic programming" and "Restricted probability computation",
<https://doi.org/10.1186/1471-2105-7-389>. -/
noncomputable def restrictedDist (q : α → ℝ) (Z : Fin m → α → ℤ) (t : ℤ) :
    ℤ →₀ ℝ :=
  (List.finRange m).foldl
    (fun Q k => (scoreStep q Q (Z k)).filter fun u =>
      intermediateThreshold (castPSSM Z) t k ≤ u) (Finsupp.single 0 1)

private lemma restrictedDist_apply [NeZero m] (q : α → ℝ) (Z : Fin m → α → ℤ) (t x : ℤ) :
    restrictedDist q Z t x = if t ≤ x then scoreDist q Z x else 0 := by
  have h := filteredFold_apply q Z (intermediateThreshold (castPSSM Z) t) (Finsupp.single 0 1) x
  rw [filteredFold] at h
  rw [restrictedDist, h, scoreDist_apply, sum_filter]
  split_ifs with htx
  · refine sum_congr rfl fun w _ => ?_
    by_cases hw : score Z w = x
    · subst hw
      have hiff := forall_intermediateThreshold_le_iff (castPSSM Z) (t : ℝ) w
      have hsc : score (castPSSM Z) w = ((score Z w : ℤ) : ℝ) := by simp [score, castPSSM]
      simp only [sub_self, Int.cast_zero, zero_add, Finsupp.single_eq_same, mul_one, ↓reduceIte]
      rw [ite_eq_left (hiff.2 (by rw [hsc]; exact_mod_cast htx))]
    · simp [hw, sub_eq_zero, Ne.symm hw]
  · refine sum_eq_zero fun w _ => ?_
    by_cases hw : score Z w = x
    · subst hw
      have hiff := forall_intermediateThreshold_le_iff (castPSSM Z) (t : ℝ) w
      have hsc : score (castPSSM Z) w = ((score Z w : ℤ) : ℝ) := by simp [score, castPSSM]
      simp only [sub_self, Int.cast_zero, zero_add]
      rw [ite_eq_right fun h => htx (by exact_mod_cast hsc ▸ hiff.1 h)]
    · simp [sub_eq_zero, Ne.symm hw]

-- The total mass of the restricted distribution.
noncomputable def restrictedTail (q : α → ℝ) (Z : Fin m → α → ℤ) (t : ℤ) : ℝ :=
  (restrictedDist q Z t).sum fun _ v => v

private lemma restrictedTail_eq [NeZero m] (q : α → ℝ) (Z : Fin m → α → ℤ) (t : ℤ) :
    restrictedTail q Z t = ∑ w with t ≤ score Z w, bgLik q w := by
  rw [← pValue_eq, pValue, restrictedTail]
  rw [Finsupp.sum_of_support_subset (restrictedDist q Z t)
    (s := (scoreDist q Z).support.filter (t ≤ ·))
    (fun u hu => by
      rw [Finsupp.mem_support_iff, restrictedDist_apply] at hu
      split_ifs at hu with htu
      · exact mem_filter.2 ⟨Finsupp.mem_support_iff.2 hu, htu⟩
      · exact absurd rfl hu) (fun _ v => v) (fun _ _ => rfl)]
  refine sum_congr rfl fun u hu => ?_
  rw [restrictedDist_apply, ite_eq_left (mem_filter.1 hu).2]

-- The minimum and maximum scores `sc_min(Z)` and `sc_max(Z)` of an integer PSSM: the sums of
-- its column minima and maxima.
def minScore (Z : Fin m → α → ℤ) : ℤ := ∑ h, univ.inf' univ_nonempty (Z h)

def maxScore (Z : Fin m → α → ℤ) : ℤ := ∑ h, univ.sup' univ_nonempty (Z h)

private lemma minScore_le_score (Z : Fin m → α → ℤ) (w : Fin m → α) : minScore Z ≤ score Z w :=
  sum_le_sum fun h _ => inf'_le (Z h) (mem_univ (w h))

private lemma score_le_maxScore (Z : Fin m → α → ℤ) (w : Fin m → α) : score Z w ≤ maxScore Z :=
  sum_le_sum fun h _ => le_sup' (Z h) (mem_univ (w h))

private lemma minScore_le_maxScore (Z : Fin m → α → ℤ) : minScore Z ≤ maxScore Z :=
  (minScore_le_score Z fun _ => Classical.arbitrary α).trans (score_le_maxScore Z _)

omit [Nonempty α] in
private lemma tail_anti {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (Z : Fin m → α → ℤ) {t t' : ℤ}
    (h : t ≤ t') :
    ∑ w with t' ≤ score Z w, bgLik q w ≤ ∑ w with t ≤ score Z w, bgLik q w :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ hw => h.trans hw)
    fun w _ _ => prod_nonneg fun k _ => hq (w k)

private lemma tail_maxScore (q : α → ℝ) (Z : Fin m → α → ℤ) :
    ∑ w with maxScore Z + 1 ≤ score Z w, bgLik q w = 0 :=
  sum_eq_zero fun w hw => absurd (mem_filter.1 hw).2 (by
    have := score_le_maxScore Z w; omega)

private lemma tail_le_minScore {q : α → ℝ} (hq : IsDist q) (Z : Fin m → α → ℤ) {t : ℤ}
    (ht : t ≤ minScore Z) : ∑ w with t ≤ score Z w, bgLik q w = 1 := by
  rw [← pValue_eq, ← tail_intCast]
  refine tail_eq_one_of_le_worst hq ((Int.cast_le.2 ht).trans ?_)
  rw [minScore, worst, Int.cast_sum]
  exact sum_le_sum fun j _ => le_inf' _ _ fun b _ => Int.cast_le.2 (inf'_le _ (mem_univ b))

-- From `t`, step down to `t - 1` while its restricted tail is at most `π`, at most `f` times.
noncomputable def thresholdScan (q : α → ℝ) (Z : Fin m → α → ℤ) (π : ℝ) : ℕ → ℤ → ℤ
  | 0, t => t
  | f + 1, t => if restrictedTail q Z (t - 1) ≤ π then thresholdScan q Z π f (t - 1) else t

/-- **p-value threshold of an integer PSSM.** For an integer-valued PSSM `Z` of length `m` over
a finite nonempty alphabet, letter weights `q` and a p-value `π`, the threshold is found by
stepping down from `t = sc_max(Z) + 1`: while `t > sc_min(Z)` and the total mass of the
restricted score distribution of `Z` for the threshold `t - 1` is at most `π`, it replaces `t` by
`t - 1`. Here `sc_min(Z)` and `sc_max(Z)` are the sums of the column minima and of the column
maxima of `Z`.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, the
definition of `T_minP(π, M)` and section "Restricted probability computation", adapted: it
recomputes the restricted distribution for each threshold instead of keeping the buffers of
LazyDistrib, <https://doi.org/10.1186/1471-2105-7-389>. -/
noncomputable def pValueThreshold (q : α → ℝ) (Z : Fin m → α → ℤ) (π : ℝ) : ℤ :=
  thresholdScan q Z π (maxScore Z + 1 - minScore Z).toNat (maxScore Z + 1)

private lemma thresholdScan_spec [NeZero m] (q : α → ℝ) (Z : Fin m → α → ℤ) (π : ℝ) :
    ∀ (f : ℕ) (t : ℤ), ∑ w with t ≤ score Z w, bgLik q w ≤ π →
      t - f ≤ thresholdScan q Z π f t ∧ thresholdScan q Z π f t ≤ t ∧
        ∑ w with thresholdScan q Z π f t ≤ score Z w, bgLik q w ≤ π ∧
        (t - f < thresholdScan q Z π f t →
          π < ∑ w with thresholdScan q Z π f t - 1 ≤ score Z w, bgLik q w)
  | 0, t, ht => ⟨by simp [thresholdScan], le_rfl, ht, fun h => by simp [thresholdScan] at h⟩
  | f + 1, t, ht => by
    rw [thresholdScan, restrictedTail_eq]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := thresholdScan_spec q Z π f (t - 1) h
      refine ⟨by push_cast; omega, by omega, h3, fun h' => h4 (by push_cast at h'; omega)⟩
    · exact ⟨by push_cast; omega, le_rfl, ht, fun _ => not_le.1 h⟩

private lemma pValueThreshold_spec [NeZero m] (q : α → ℝ) (Z : Fin m → α → ℤ) {π : ℝ}
    (hπ : 0 ≤ π) :
    minScore Z ≤ pValueThreshold q Z π ∧
      ∑ w with pValueThreshold q Z π ≤ score Z w, bgLik q w ≤ π ∧
      (minScore Z < pValueThreshold q Z π →
        π < ∑ w with pValueThreshold q Z π - 1 ≤ score Z w, bgLik q w) := by
  have hle := minScore_le_maxScore Z
  obtain ⟨h1, -, h3, h4⟩ := thresholdScan_spec q Z π (maxScore Z + 1 - minScore Z).toNat
    (maxScore Z + 1) (by rw [tail_maxScore]; exact hπ)
  rw [Int.toNat_of_nonneg (by omega)] at h1 h4
  exact ⟨by rw [pValueThreshold]; omega, h3, fun h => h4 (by rw [pValueThreshold] at h; omega)⟩

private lemma pValueThreshold_isLeast [NeZero m] {q : α → ℝ} (hq : ∀ a, 0 ≤ q a)
    (Z : Fin m → α → ℤ) {π : ℝ} (hπ : 0 ≤ π) :
    IsLeast {t | minScore Z ≤ t ∧ ∑ w with t ≤ score Z w, bgLik q w ≤ π}
      (pValueThreshold q Z π) := by
  obtain ⟨h1, h2, h3⟩ := pValueThreshold_spec q Z hπ
  refine ⟨⟨h1, h2⟩, fun t ⟨ht1, ht2⟩ => ?_⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  exact absurd ((h3 (by omega)).trans_le (tail_anti hq Z (by omega))) (not_lt.2 ht2)

private lemma pValueThreshold_isLeast_of_lt_one [NeZero m] {q : α → ℝ} (hq : IsDist q)
    (Z : Fin m → α → ℤ) {π : ℝ} (hπ : 0 ≤ π) (hπ1 : π < 1) :
    IsLeast {t | ∑ w with t ≤ score Z w, bgLik q w ≤ π} (pValueThreshold q Z π) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := pValueThreshold_isLeast hq.1 Z hπ
  refine ⟨h2, fun t ht => ?_⟩
  by_cases htm : minScore Z ≤ t
  · exact h3 ⟨htm, ht⟩
  · have ht' : ∑ w with t ≤ score Z w, bgLik q w ≤ π := ht
    rw [tail_le_minScore hq Z (by omega)] at ht'
    exact absurd ht' (not_le.2 hπ1)

omit [Nonempty α] in
private lemma scoreDist_perm (q : α → ℝ) (Z : Fin m → α → ℤ) (σ : Equiv.Perm (Fin m)) :
    scoreDist q (fun h => Z (σ h)) = scoreDist q Z := by
  ext t
  rw [← scoreMass_intCast, ← scoreMass_intCast]
  exact scoreMass_perm q (fun i b => (Z i b : ℝ)) σ t

end Distribution

/-! ## Intermediate thresholds for PSSM search -/

open MathlibExt.Probability.FiniteDist in
/-- **Intermediate thresholds for PSSM search** (Beckstette, Homann, Giegerich and Kurtz 2006).
Let `M` be a PSSM of length `m ≥ 1` over a finite nonempty alphabet `α` and `th` a real
threshold, with intermediate thresholds `th_d` and prefix scores `pfxsc_d`.

1. (Lemma 1) For every word `w` of length `m`, `pfxsc_d(w, M) ≥ th_d` for all `d ∈ [0, m - 1]` if
   and only if `sc(w, M) ≥ th`.
2. (LAsearch) For every text `S`, LAsearch returns the increasing list of the positions
   `j ∈ [0, |S| - m]` with `sc(S[j..j+m-1], M) ≥ th`, at cost `∑_j k_j`, where
   `k_j = min(m, ℓ_j + 1) ≤ m` is the number of positions it evaluates at `j` and `ℓ_j` is the
   number of leading depths `0, 1, …` of the window `S[j..j+m-1]` whose prefix scores meet their
   intermediate thresholds.
3. (ESAsearch) Two words that agree at the positions `0, …, d` have the same prefix score of
   depth `d`. For every linear order on `α`, every text `S` of length `n`, every rank `i < n` of
   the suffix array of `S` and every `L` at most the length of the suffix at rank `i`, the ranks
   `r ≥ i` whose suffix has the same first `L` letters as the suffix at rank `i` are exactly
   those with `r < J`, where `J` is the rank reached from `i + 1` by replacing the current rank
   `j` with `skp[j]` while `j < n` and `lcp[j] ≥ L` (`skp` the skip table, `lcp[0] = 0` and
   `lcp[j]` the longest-common-prefix length of the suffixes at ranks `j - 1` and `j`); and
   ESAsearch returns the suffix array of `S` filtered to the positions `p ∈ [0, n - m]` with
   `sc(S[p..p+m-1], M) ≥ th`.
4. (Lemma 2) For every surjective map `Φ : α → β` to a type with decidable equality, every
   word `w` has `sc(w, M) ≤ sc(Φ(w), M̲)` for the alphabet-reduced PSSM `M̲`; every match
   position of `M` in a text `S` is a match position of `M̲` in `Φ(S)` (the text with `Φ` applied
   letterwise), and the match positions of `M̲` in `Φ(S)` at which `M` scores at least `th` are,
   in increasing order, the match positions of `M` in `S`.
5. (Restricted probability computation) For every integer PSSM `Z` of length `m`, letter
   weights `q` and integers `t`, `u`, the restricted score distribution of `Z` for `t` gives `u`
   the weight `∑_{w : sc(w, Z) = u} ∏_i q(w_i)` if `u ≥ t` and `0` otherwise. If `q` is a
   probability distribution and `0 ≤ π`, the p-value threshold of `Z` for `π` is the least integer
   `t ≥ sc_min(Z)` whose tail probability `P(sc(X, Z) ≥ t) = ∑_{w : sc(w, Z) ≥ t} ∏_i q(w_i)`
   is at most `π`, and for `π < 1` it is the least integer with tail probability at most `π`.
   For every permutation `σ` of the positions, the matrix `(h, a) ↦ Z(σ(h), a)` has the same
   score distribution `t ↦ ∑_{w : sc(w, Z) = t} ∏_i q(w_i)` as `Z`.

Here a match position of a PSSM in a text `S` is a position `p ∈ [0, |S| - m]` whose window
`S[p..p+m-1]` scores at least `th`, and `sc_min(Z)` is the sum of the column minima of `Z`.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and
software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, Lemma
1, the sections on LAsearch and ESAsearch, Definition 2 and Lemma 2, and sections "Restricted
probability computation" and "Lazy evaluation of the permuted matrix",
<https://doi.org/10.1186/1471-2105-7-389>. -/
theorem intermediate_thresholds_pssm_search [NeZero m] (M : Fin m → α → ℝ) (th : ℝ) :
    (∀ w : Fin m → α,
      (∀ d, intermediateThreshold M th d ≤ prefixScore M w d) ↔ th ≤ score M w) ∧
    (∀ S : List α, (laSearch M th S).ret = matchList M th S ∧
      (laSearch M th S).time =
        ∑ j : Fin (S.length + 1 - m), min m (passDepth M th (textWindow S j) + 1) ∧
      ∀ j : Fin (S.length + 1 - m), min m (passDepth M th (textWindow S j) + 1) ≤ m) ∧
    (∀ (w w' : Fin m → α) (d : Fin m), (∀ e ≤ d, w e = w' e) →
      prefixScore M w d = prefixScore M w' d) ∧
    (∀ [LinearOrder α] (S : List α) (i L : ℕ), i < S.length →
      L ≤ (suffix S ((suffixArray S).getD i 0)).length → ∀ r : ℕ,
        (i ≤ r ∧ r < S.length ∧ (suffix S ((suffixArray S).getD r 0)).take L =
            (suffix S ((suffixArray S).getD i 0)).take L) ↔
          (i ≤ r ∧ r < skipChain S L (i + 1))) ∧
    (∀ [LinearOrder α] (S : List α),
      esaSearch M th S = (suffixArray S).filter fun p => decide (IsMatch M th S p)) ∧
    (∀ {β : Type u} [DecidableEq β] (Φ : α → β) (hΦ : Function.Surjective Φ),
      (∀ w : Fin m → α, score M w ≤ score (reducedPSSM M Φ hΦ) (Φ ∘ w)) ∧
      ∀ S : List α, (∀ p, IsMatch M th S p → IsMatch (reducedPSSM M Φ hΦ) th (S.map Φ) p) ∧
        (matchList (reducedPSSM M Φ hΦ) th (S.map Φ)).filter
          (fun p => decide (IsMatch M th S p)) = matchList M th S) ∧
    (∀ (Z : Fin m → α → ℤ) (q : α → ℝ) (t u : ℤ),
      restrictedDist q Z t u = if t ≤ u then ∑ w with score Z w = u, bgLik q w else 0) ∧
    (∀ (Z : Fin m → α → ℤ) (q : α → ℝ), IsDist q → ∀ π : ℝ, 0 ≤ π →
      IsLeast {t | minScore Z ≤ t ∧ ∑ w with t ≤ score Z w, bgLik q w ≤ π}
          (pValueThreshold q Z π) ∧
        (π < 1 → IsLeast {t | ∑ w with t ≤ score Z w, bgLik q w ≤ π} (pValueThreshold q Z π))) ∧
    (∀ (Z : Fin m → α → ℤ) (q : α → ℝ) (σ : Equiv.Perm (Fin m)),
      scoreDist q (fun h => Z (σ h)) = scoreDist q Z) :=
  ⟨forall_intermediateThreshold_le_iff M th,
    fun S => ⟨laSearch_ret M th S, laSearch_time M th S, fun _ => min_le_left _ _⟩,
    fun _ _ d h => prefixScore_congr M d h,
    fun S _ _ hi hL r => take_suffix_eq_iff S hi hL r,
    fun S => esaSearch_eq M th S,
    fun Φ hΦ => ⟨score_le_score_reducedPSSM M hΦ, fun S =>
      ⟨fun _ h => isMatch_reducedPSSM hΦ h, filter_matchList_reducedPSSM M hΦ th S⟩⟩,
    fun Z q t u => by rw [restrictedDist_apply, scoreDist_apply],
    fun Z q hq π hπ => ⟨pValueThreshold_isLeast hq.1 Z hπ,
      fun hπ1 => pValueThreshold_isLeast_of_lt_one hq Z hπ hπ1⟩,
    fun Z q σ => scoreDist_perm q Z σ⟩

end Cslib.Bioinformatics.Motifs.PWM.Lookahead
