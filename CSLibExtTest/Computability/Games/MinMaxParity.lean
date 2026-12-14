/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.MinMaxParity

/-!
# Tests for reversing priorities between min-parity and max-parity games

* A two-position game whose plays alternate between the priorities `1` and `2`. Under the
  max-parity condition the even player wins the alternating play, while its least priority
  occurring infinitely often is `1`, so under the min-parity condition the odd player wins it.
  The theorem, with `d = D = 2`, gives the play to the odd player of the game with the reversed
  priorities `2 - p`.
* On an arena, vertex priorities enter as the colouring `p ∘ source`.
* The evenness of `D` is needed: on the one-loop arena with colour `0`, the min-parity condition
  holds for the only play, but the max-parity condition of the colour `1 - 0 = 1` fails for it.
-/

namespace Cslib.Games.MinMaxParityTests

open Filter ωSequence

universe v w

/-- Two positions owned by the even player, each moving to the other; `true` has priority `2`
and `false` has priority `1`. -/
private def alt : ParityGame Bool where
  owner _ := .even
  Move v w := w = !v
  priority b := if b then 2 else 1
  serial v := ⟨!v, rfl⟩

/-- The play `false, true, false, true, …` of `alt`. -/
private def altPlay : ωSequence Bool := fun k => decide (k % 2 = 1)

private theorem altPlay_isPlay : alt.IsPlay altPlay := by
  intro i
  change decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Nat.add_mod]

private theorem altPriority (k : ℕ) :
    (altPlay.map alt.priority) k = if k % 2 = 1 then 2 else 1 := by
  change (if decide (k % 2 = 1) then 2 else 1) = _
  simp

private theorem altPriority_mem (k : ℕ) :
    (altPlay.map alt.priority) k = 1 ∨ (altPlay.map alt.priority) k = 2 := by
  rw [altPriority]
  split_ifs <;> simp

private theorem frequently_altPriority (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∃ᶠ k in atTop, (altPlay.map alt.priority) k = m := by
  rw [frequently_atTop]
  intro a
  rcases hm with rfl | rfl
  · exact ⟨2 * a, by omega, by rw [altPriority, ite_eq_right (by omega)]⟩
  · exact ⟨2 * a + 1, by omega, by rw [altPriority, ite_eq_left (by omega)]⟩

/-- Under the max-parity condition of `alt`, the even player wins the alternating play. -/
example : alt.WonBy .even altPlay :=
  (parityEven_iff_frequently_two altPriority_mem).mpr (frequently_altPriority 2 (.inr rfl))

/-- Under the min-parity condition, the least priority occurring infinitely often in the
alternating play is the odd priority `1`. -/
private theorem alt_minOdd : ∃ n, Odd n ∧ IsLeast (infOcc (altPlay.map alt.priority)) n := by
  refine ⟨1, odd_one, frequently_altPriority 1 (.inl rfl), fun x hx => ?_⟩
  obtain ⟨k, -, hk⟩ := frequently_atTop.mp hx 0
  rcases altPriority_mem k with h | h <;> omega

/-- So the even player does not win it under the min-parity condition: the conventions differ. -/
example : ¬ ∃ n, Even n ∧ IsLeast (infOcc (altPlay.map alt.priority)) n := by
  rintro ⟨n, hn, hleast⟩
  obtain ⟨m, hm, hmleast⟩ := alt_minOdd
  rw [hleast.unique hmleast] at hn
  exact Nat.not_even_iff_odd.mpr hm hn

/-- The theorem with `d = D = 2`: the odd player wins the alternating play in the game with the
reversed priorities `2 - p`. -/
example : ParityGame.WonBy { alt with priority := fun v => 2 - alt.priority v } .odd altPlay :=
  (((minParity_maxParity_reversed.{0, 0, 0} le_rfl even_two).1 alt
    fun v => by cases v <;> simp [alt]).1 altPlay).2.1 alt_minOdd

/-- On an arena, priorities on the vertices are the colouring of each edge by the priority of its
source; the theorem applies to them. -/
example (A : Arena.{v, w}) (q : A.Vertex → ℕ) (hq : ∀ x, q x ≤ 4) :
    Arena.condition (fun e => q (A.source e)) {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n} =
      Arena.condition (fun e => 4 - q (A.source e)) {ps | ParityEven ps} :=
  ((minParity_maxParity_reversed.{0, v, w} le_rfl (by decide : Even 4)).2 A _ fun e => hq _).1

/-- The arena with one vertex and one loop. -/
private def loop : Arena where
  Vertex := Unit
  Edge := Unit
  source _ := ()
  target _ := ()
  total _ := ⟨(), rfl⟩
  owner _ := .even

/-- The only play of `loop`. -/
private def loopPlay : loop.Play where
  start := ()
  edges := const ()
  first_edge := rfl
  adjacent _ := rfl

private theorem infOcc_const (a : ℕ) : infOcc (const a) = {a} := by
  ext m
  change (∃ᶠ _ in atTop, a = m) ↔ m = a
  rw [frequently_const]
  exact eq_comm

/-- With the odd `D = 1`, the colour `0` gives different conditions: the min-parity condition
holds for the only play, but the max-parity condition of the colour `1 - 0 = 1` does not. -/
example : Arena.condition (fun _ : loop.Edge => 0) {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n} ≠
    Arena.condition (fun _ : loop.Edge => 1 - 0) {ps | ParityEven ps} := by
  intro h
  have hmin : loopPlay ∈
      Arena.condition (fun _ : loop.Edge => 0) {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n} := by
    change ∃ n, Even n ∧ IsLeast (infOcc (const 0)) n
    rw [infOcc_const]
    exact ⟨0, ⟨0, rfl⟩, isLeast_singleton⟩
  rw [h] at hmin
  obtain ⟨n, hn, hmax⟩ := (show ParityEven (const 1) from hmin)
  rw [isMaxInfOcc_iff_isGreatest_infOcc, infOcc_const] at hmax
  rw [hmax.1] at hn
  exact Nat.not_even_one hn

end Cslib.Games.MinMaxParityTests
