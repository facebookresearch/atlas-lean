/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.IndexSubsetSum
public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.GameTheory.WeightedVoting

@[expose] public section

/-!
# A swing is a short certificate of positive power

The input is a binary weighted voting game `[q; w]`, a list `w` of `n` natural-number weights
and a quota `q > 0`, and a player `i`. A **certificate** is a bit vector `c : Fin n → Bool`, `n`
bits, naming the coalition `S = {j ≠ i | c j}`. `swingCheck` adds the selected weights and accepts
when `w(S) < q ≤ w(S) + wᵢ`.

## Main results

* `swingCheck_ret_iff`: the checker accepts exactly when `S` is a swing for `i`.
* `exists_swingCheck_iff`: for a list of natural weights, a positive quota `q` and a player `i`,
  some certificate is accepted if and only if the Shapley–Shubik power of `i` in the weighted
  voting game `[q; w]` is positive. The quota must be positive for the game to be defined; the
  return and counting lemmas need no such hypothesis. This reuses the library's positive-swing
  equivalence `WeightedVoting.shapleyFormula_weightedGame_pos_iff_exists_coalition`.
* `swingCheck_time`, `swingCheck_time_le`: the exact count on the path taken, at most
  `3 n + 3`: one bit read per position, one index comparison per set bit, one addition per
  selected weight, the comparison `w(S) < q`, and the addition `w(S) + wᵢ` and comparison with
  `q` only when the first comparison holds.
* `selectedWeight_ret_le`: every running sum of the selected weights is at most the total
  weight `∑ w`.

## What this does not prove

These are statements about the checker's counted events: bit reads, index comparisons, additions
and comparisons. They are not a Turing-machine or bit-level running-time theorem, and it does not
formalize the class NP: membership of positive power in the canonical class NP needs a machine
and an encoding that are not built here.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open Cslib.Algorithms.Lean
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

/-- **Timed sum of the selected weights.** Walk the positions; at each, read its bit (one counted
event); if it is set, compare the position with `i` (one counted event); if they differ, add the
weight (one counted event). -/
def selectedWeight (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    List (Fin w.length) → TimeM ℕ ℕ
  | [] => pure 0
  | j :: js => do
    let r ← selectedWeight w i c js
    TimeM.tick 1
    if c j then do
      TimeM.tick 1
      if j ≠ i then do
        TimeM.tick 1
        pure (w.get j + r)
      else pure r
    else pure r

/-- **The certificate's coalition.** The players other than `i` whose bit is set. -/
def certCoalition (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    Finset (Fin w.length) :=
  univ.filter fun j => c j ∧ j ≠ i

/-- **Swing checker.** Accept the certificate `c` when its coalition `S` has
`w(S) < q ≤ w(S) + wᵢ`. After the sum, one counted comparison `w(S) < q`; only if it holds, one
counted addition `w(S) + wᵢ` and one counted comparison with `q`. -/
def swingCheck (w : List ℕ) (q : ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    TimeM ℕ Bool := do
  let s ← selectedWeight w i c (List.finRange w.length)
  TimeM.tick 1
  if s < q then do
    TimeM.tick 1
    let total := s + w.get i
    TimeM.tick 1
    pure (decide (q ≤ total))
  else pure false

theorem selectedWeight_ret (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool)
    (js : List (Fin w.length)) :
    (selectedWeight w i c js).ret = ((js.filter fun j => c j ∧ j ≠ i).map w.get).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hji : j = i
    · subst hji
      cases hc : c j <;> simp [selectedWeight, hc, ih]
    · cases hc : c j <;> simp [selectedWeight, hc, hji, ih]

theorem selectedWeight_time (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool)
    (js : List (Fin w.length)) :
    (selectedWeight w i c js).time = js.length + (js.filter fun j => c j).length +
      (js.filter fun j => c j ∧ j ≠ i).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hstep : (selectedWeight w i c (j :: js)).time = (selectedWeight w i c js).time + 1 +
        (if c j then 1 + (if j ≠ i then 1 else 0) else 0) := by
      by_cases hji : j = i
      · subst hji
        cases hc : c j <;> simp [selectedWeight, hc]
      · cases hc : c j <;> simp [selectedWeight, hc, hji]
    rw [hstep, ih]
    simp only [List.filter_cons, List.length_cons]
    split_ifs <;> simp_all <;> omega

/-- **The checker sums the certificate's coalition.** -/
theorem selectedWeight_finRange_ret (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    (selectedWeight w i c (List.finRange w.length)).ret =
      ∑ j ∈ certCoalition w i c, w.get j := by
  rw [selectedWeight_ret, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  congr 1
  ext j
  simp [certCoalition]

/-- **Every running sum is at most the total weight.** For every duplicate-free list of positions
(in particular every suffix of `0, …, n - 1`, the lists the recursion visits), the selected sum is
at most `∑ w`. -/
theorem selectedWeight_ret_le (w : List ℕ) (i : Fin w.length) (c : Fin w.length → Bool)
    (js : List (Fin w.length)) (hjs : js.Nodup) :
    (selectedWeight w i c js).ret ≤ w.sum := by
  rw [selectedWeight_ret, ← List.sum_toFinset _ (hjs.filter _)]
  exact List.sum_getElem_le_sum w _

theorem swingCheck_ret_iff (w : List ℕ) (q : ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    (swingCheck w q i c).ret = true ↔
      ∑ j ∈ certCoalition w i c, w.get j < q ∧
        q ≤ ∑ j ∈ certCoalition w i c, w.get j + w.get i := by
  simp only [swingCheck, TimeM.ret_bind, selectedWeight_finRange_ret]
  split_ifs with h
  · simp only [TimeM.ret_bind, TimeM.ret_pure, decide_eq_true_eq]
    exact ⟨fun hq => ⟨h, hq⟩, fun hh => hh.2⟩
  · simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
    exact fun hh => h hh.1

/-- **A swing certificate exists exactly when the player has positive power.** For a list `w` of
natural weights, a positive quota `q` and a player `i`, some bit vector is accepted by
`swingCheck w q i` if and only if the Shapley–Shubik power of `i` in the weighted voting game
`[q; w]` is positive. -/
theorem exists_swingCheck_iff (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (∃ c : Fin w.length → Bool, (swingCheck w q i c).ret = true) ↔
      0 < shapleyFormula (weightedGame w.get q hq) i := by
  rw [shapleyFormula_weightedGame_pos_iff_exists_coalition]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨certCoalition w i c, by simp [certCoalition], (swingCheck_ret_iff w q i c).1 hc⟩
  · rintro ⟨S, hiS, hS⟩
    refine ⟨fun j => decide (j ∈ S), (swingCheck_ret_iff w q i _).2 ?_⟩
    have hcs : certCoalition w i (fun j => decide (j ∈ S)) = S := by
      ext j
      simp only [certCoalition, mem_filter, mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hji => hiS (hji ▸ h)⟩⟩
    rwa [hcs]

/-- **The positions whose bit is set.** -/
def certSelected (w : List ℕ) (c : Fin w.length → Bool) : Finset (Fin w.length) :=
  univ.filter fun j => c j

/-- **Exact counted events of the checker**, on the path it takes: `n` bit reads, one index
comparison per set bit, one addition per selected weight, the comparison `w(S) < q`, and, only
when it holds, the addition `w(S) + wᵢ` and the comparison with `q`. -/
theorem swingCheck_time (w : List ℕ) (q : ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    (swingCheck w q i c).time = w.length + (certSelected w c).card +
      (certCoalition w i c).card + 1 +
        if ∑ j ∈ certCoalition w i c, w.get j < q then 2 else 0 := by
  have h1 : ((List.finRange w.length).filter fun j => c j ∧ j ≠ i).toFinset =
      certCoalition w i c := by
    ext j
    simp [certCoalition]
  have h2 : ((List.finRange w.length).filter fun j => c j).toFinset = certSelected w c := by
    ext j
    simp [certSelected]
  have hs := selectedWeight_finRange_ret w i c
  simp only [swingCheck, TimeM.time_bind, TimeM.time_tick, selectedWeight_time,
    List.length_finRange]
  have l1 : ((List.finRange w.length).filter fun j => c j ∧ j ≠ i).length =
      (certCoalition w i c).card := by
    rw [← h1, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have l2 : ((List.finRange w.length).filter fun j => c j).length = (certSelected w c).card := by
    rw [← h2, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  rw [l1, l2, hs]
  split_ifs <;> simp

/-- **At most `3 n + 3` counted events.** -/
theorem swingCheck_time_le (w : List ℕ) (q : ℕ) (i : Fin w.length) (c : Fin w.length → Bool) :
    (swingCheck w q i c).time ≤ 3 * w.length + 3 := by
  rw [swingCheck_time]
  have h1 := card_le_univ (certCoalition w i c)
  have h2 := card_le_univ (certSelected w c)
  rw [Fintype.card_fin] at h1 h2
  split_ifs <;> omega

end Cslib.Algorithms.Lean.CoalitionalGames
