/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.IndexSubsetSum
public import CSLibExt.Algorithms.Lean.DynamicProgramming.ExactSubsetSum
public import MathlibExt.GameTheory.WeightedVoting

@[expose] public section

/-!
# Positive power by subset sums, in pseudo-polynomial time

Input: a binary weighted voting game `[q; w]` (`w` a list of `n` natural-number weights, quota
`q > 0`) and a player `i`. `positivePower` removes `i`'s weight from the list, runs this
repository's exact subset-sum procedure `exactSubsetSum`
(`CSLibExt/Algorithms/Lean/DynamicProgramming/ExactSubsetSum.lean`) on the rest with target
`q - 1`, obtaining the largest coalition weight `r` below the quota among coalitions without `i`,
and answers whether `q ≤ r + wᵢ`. For `q > 0` that is the test "some subset sum lies in
`[q - wᵢ, q)`": the largest sum below `q` is in that interval exactly when some sum is. (For
`q = 0` the procedure answers `true`, although `[0, 0)` holds no sum; the correctness theorems
assume `0 < q`.)

## Main results

* `positivePower_ret_iff`: for a quota `q > 0`, the answer is `true` exactly when the
  Shapley–Shubik power of `i`, the library's `shapleyFormula` of `weightedGame`, is positive. The
  proof combines `exactSubsetSum_optimal` with the library's positive-swing equivalence
  `shapleyFormula_weightedGame_pos_iff_exists_coalition`.
* `positivePower_time`: for every quota, the counted events are exactly `i + 1` countdown steps,
  the subset-sum events and two final events.
* `positivePower_time_le`: for a quota `q > 0`, at most `2 n + 3 + (7 n + 1) · min(q, ∑ w + 1)`
  counted events, from `exactSubsetSum_time_le_numeric`; `positivePower_time_le_mul`: for
  `q > 0`, at most `2 n + 3 + (7 n + 1) q`, polynomial in `n` and the **value** `q`.
* `positivePower_time_ge_powers_of_two`: on `[2 ^ k; 1, 1, 2, 4, …, 2 ^ (k - 1)]`, asking about
  the first player, this implementation makes at least `2 ^ k - 1` counted events.

A separate calculation, not a theorem here: in ordinary binary the numbers of that family take
`k (k + 1) / 2 + k + 2` bits (the weights `2 ^ j` take `j + 1` bits each), so on this family the
count is exponential in `k` and in the quota's bit length, and superpolynomial, though not
exponential, in the total binary input length. No input length is defined or quantified over in
this file.

## Cost model and units

The counted events are those of `exactSubsetSum` (initial and phase assignments,
shifted additions, merge comparisons, adjacent-equality decisions, target decisions, final
maximum decisions), plus one countdown step per position visited while removing `i` (`i + 1`
steps), and the final addition `r + wᵢ` and comparison with `q`. Each counted event has unit
cost. They are not all operations on natural numbers: the list assignments are counted too. This
is an event count, not a bit complexity or Turing-machine running time; operand sizes are neither
bounded nor charged here (`PositivePowerBitCost` caps the weights, bounds every subset-sum
operand below `2 q`, charges the countdown counters separately and composes a bit charge).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.ExactSubsetSum
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

/-- **Timed removal of one position.** Walk the list with a countdown from `k`: each visited
position is one counted counter test. For `k < w.length` it returns the entry at `k` and the list
with that entry removed, after `k + 1` counted steps (`removeAt_ret`, `removeAt_time`). For
`k ≥ w.length` nothing is removed: it walks the whole list and returns the junk value `(0, w)`
(`removeAt_of_length_le`). -/
def removeAt : List ℕ → ℕ → TimeM ℕ (ℕ × List ℕ)
  | [], _ => pure (0, [])
  | x :: xs, 0 => do
    TimeM.tick 1
    pure (x, xs)
  | x :: xs, k + 1 => do
    TimeM.tick 1
    let r ← removeAt xs k
    pure (r.1, x :: r.2)

theorem removeAt_ret (w : List ℕ) (k : ℕ) (hk : k < w.length) :
    (removeAt w k).ret = (w[k], w.eraseIdx k) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [removeAt, TimeM.ret_bind, TimeM.ret_pure]
      rw [ih k (by simpa using hk)]
      simp

theorem removeAt_time (w : List ℕ) (k : ℕ) (hk : k < w.length) :
    (removeAt w k).time = k + 1 := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [removeAt, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [ih k (by simpa using hk)]
      omega

/-- **Out of range, `removeAt` removes nothing.** For `w.length ≤ k` it returns `(0, w)` after
`w.length` counted steps. -/
theorem removeAt_of_length_le (w : List ℕ) (k : ℕ) (hk : w.length ≤ k) :
    (removeAt w k).ret = (0, w) ∧ (removeAt w k).time = w.length := by
  induction w generalizing k with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨h1, h2⟩ := ih k (by simpa using hk)
      simp only [removeAt, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, h1, h2, List.length_cons]
      refine ⟨trivial, by omega⟩

/-- **Positive power by subset sums, at a position.** For `k < w.length`: remove entry `k`, run the
exact subset-sum procedure on the rest with target `q - 1`, then one counted addition `r + wₖ` and
one counted comparison with `q`. For `k ≥ w.length`, `removeAt` removes nothing and the junk entry
`0` is used. -/
def positivePowerAt (w : List ℕ) (q k : ℕ) : TimeM ℕ Bool := do
  let r ← removeAt w k
  let best ← exactSubsetSum r.2 (q - 1)
  TimeM.tick 1
  let total := best + r.1
  TimeM.tick 1
  pure (decide (q ≤ total))

/-- **Positive power by subset sums.** For a quota `q > 0`, `true` exactly when some coalition
without `i` has weight in `[q - wᵢ, q)` (`positivePower_ret_iff_exists`). For `q = 0` it returns
`true` (`positivePower_ret_of_quota_zero`). -/
def positivePower (w : List ℕ) (q : ℕ) (i : Fin w.length) : TimeM ℕ Bool :=
  positivePowerAt w q i.val

theorem positivePower_ret (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (positivePower w q i).ret =
      decide (q ≤ (exactSubsetSum (otherWeights w i) (q - 1)).ret + w.get i) := by
  simp only [positivePower, positivePowerAt, TimeM.ret_bind, TimeM.ret_pure,
    removeAt_ret w i i.isLt, otherWeights_eq_eraseIdx, List.get_eq_getElem]

/-- **The degenerate quota.** For `q = 0` the procedure answers `true`, whatever the weights. -/
theorem positivePower_ret_of_quota_zero (w : List ℕ) (i : Fin w.length) :
    (positivePower w 0 i).ret = true := by
  rw [positivePower_ret]
  simp

/-- **The answer is a swing test.** For a positive quota, `positivePower` answers `true`
exactly when some coalition `S` without `i` has `w(S) < q ≤ w(S) + wᵢ`. -/
theorem positivePower_ret_iff_exists (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePower w q i).ret = true ↔
      ∃ S : Finset (Fin w.length), i ∉ S ∧ ∑ j ∈ S, w.get j < q ∧
        q ≤ ∑ j ∈ S, w.get j + w.get i := by
  rw [positivePower_ret, decide_eq_true_eq]
  obtain ⟨⟨ys, hys, hsum⟩, hle, hmax⟩ := exactSubsetSum_optimal (otherWeights w i) (q - 1)
  constructor
  · intro h
    obtain ⟨S, hiS, hS⟩ := (exists_sublist_otherWeights_iff w i _).1 ⟨ys, hys, hsum⟩
    exact ⟨S, hiS, by omega, by omega⟩
  · rintro ⟨S, hiS, hlt, hge⟩
    obtain ⟨zs, hzs, hzsum⟩ := (exists_sublist_otherWeights_iff w i _).2 ⟨S, hiS, rfl⟩
    have := hmax zs hzs (by omega)
    omega

/-- **Correctness: the answer is positivity of the Shapley–Shubik power.** For a positive quota
`q`, `positivePower w q i` returns `true` exactly when player `i` has positive Shapley–Shubik
power in the weighted voting game `[q; w]`. -/
theorem positivePower_ret_iff (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePower w q i).ret = true ↔ 0 < shapleyFormula (weightedGame w.get q hq) i := by
  rw [positivePower_ret_iff_exists w q hq, shapleyFormula_weightedGame_pos_iff_exists_coalition]

/-- **A quota above the total weight leaves everyone powerless.** For a positive quota `q` above
the total weight `∑ w`, `positivePower w q i` answers `false` for every player `i`. -/
theorem positivePower_ret_of_sum_lt (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length)
    (hW : w.sum < q) : (positivePower w q i).ret = false := by
  rw [← Bool.not_eq_true, positivePower_ret_iff_exists w q hq]
  rintro ⟨S, hiS, -, hge⟩
  have h : ∑ j ∈ insert i S, w.get j ≤ w.sum := List.sum_getElem_le_sum w (insert i S)
  rw [sum_insert hiS] at h
  omega

/-- **Exact counted events**: `i + 1` countdown steps to remove `i`, then the subset-sum
events, then one addition and one comparison. -/
theorem positivePower_time (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (positivePower w q i).time =
      (i.val + 1) + (exactSubsetSum (otherWeights w i) (q - 1)).time + 2 := by
  simp only [positivePower, positivePowerAt, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    removeAt_time w i i.isLt, removeAt_ret w i i.isLt, otherWeights_eq_eraseIdx]
  omega

/-- **Pseudo-polynomial bound.** At most `2 n + 3 + (7 n + 1) · min(q, ∑ w + 1)` counted events
for `n` players, quota `q > 0` and weights `w`. -/
theorem positivePower_time_le (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePower w q i).time ≤
      2 * w.length + 3 + (7 * w.length + 1) * min q (w.sum + 1) := by
  rw [positivePower_time]
  have hi := i.isLt
  have h := exactSubsetSum_time_le_numeric (otherWeights w i) (q - 1)
  have hl := length_otherWeights_le w i
  have hs := sum_otherWeights_le w i
  have hm : min (q - 1 + 1) ((otherWeights w i).sum + 1) ≤ min q (w.sum + 1) := by omega
  have hc : (7 * (otherWeights w i).length + 1) * min (q - 1 + 1) ((otherWeights w i).sum + 1)
      ≤ (7 * w.length + 1) * min q (w.sum + 1) :=
    Nat.mul_le_mul (by omega) hm
  omega

/-- **`O(n q)` counted events.** For a positive quota `q`, `positivePower w q i` makes at most
`2 n + 3 + (7 n + 1) q` counted events for `n` players. -/
theorem positivePower_time_le_mul (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePower w q i).time ≤ 2 * w.length + 3 + (7 * w.length + 1) * q :=
  (positivePower_time_le w q hq i).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _)

/-- The weights `1, 2, 4, …, 2 ^ (k - 1)`. -/
def powersOfTwo (k : ℕ) : List ℕ := (List.range k).map (2 ^ ·)

theorem otherWeights_cons_zero (a : ℕ) (ws : List ℕ) :
    otherWeights (a :: ws) ⟨0, Nat.succ_pos _⟩ = ws := by
  rw [otherWeights_eq_eraseIdx]
  rfl

/-- **At least `2 ^ k - 1` counted events on the powers-of-two family.** On the game
`[2 ^ k; 1, 1, 2, 4, …, 2 ^ (k - 1)]`, asking about the first player, this implementation of
`positivePower` makes at least `2 ^ k - 1` counted events. -/
theorem positivePower_time_ge_powers_of_two (k : ℕ) :
    2 ^ k - 1 ≤ (positivePower (1 :: powersOfTwo k) (2 ^ k) ⟨0, Nat.succ_pos _⟩).time := by
  rw [positivePower_time, otherWeights_cons_zero]
  have := exactSubsetSum_time_ge_powers_of_two k
  rw [powersOfTwo]
  omega

end Cslib.Algorithms.Lean.CoalitionalGames
