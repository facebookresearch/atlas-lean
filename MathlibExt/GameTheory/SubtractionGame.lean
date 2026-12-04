/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import MathlibExt.GameTheory.SpragueGrundy
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Subtraction games with max-symmetric move sets

A move in a one-heap subtraction game removes a positive number of counters from a finite
set of allowed sizes. The game uses the Sprague–Grundy predicate `IsP` for losing positions.

Flammenkamp's theorem gives pure periodicity for max-symmetric move sets. The proof is promoted
from the Formal-Math repository's FormalizedPapers formalization
`FormalizedPapers.Combinatorics.LarssonSaha2024.SubtractionGames.Main` of Urban Larsson and
Indrajit Saha, *A brief conversation about subtraction games*, arXiv:2405.20054v2, p. 7.
-/

namespace MetaMathlibExt.SpragueGrundy.SubtractionGame

/-- The normal-play impartial game with starting heap `start`. From heap `n` a move subtracts
a size `s ∈ S` with `0 < s ≤ n`. -/
public abbrev game (S : Finset ℕ) (start : ℕ) : ImpartialGame where
  Pos := ℕ
  eqDec := inferInstance
  moves n := (S.filter fun s => 0 < s ∧ s ≤ n).image (n - ·)
  rank := id
  rank_lt := by
    intro n q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hpos, hle⟩ := Finset.mem_filter.mp hs
    exact Nat.sub_lt (by omega) hpos
  start := start

/-- A move from heap `n` to heap `q` is legal exactly when it subtracts an allowed positive
size at most `n`. -/
public theorem mem_game_moves {S : Finset ℕ} {start n q : ℕ} :
    q ∈ (game S start).moves n ↔ ∃ s ∈ S, 0 < s ∧ s ≤ n ∧ n - s = q := by
  change q ∈ (S.filter fun s => 0 < s ∧ s ≤ n).image (n - ·) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, and_assoc]

/-- A heap is a losing position if and only if each legal subtraction leaves a winning
position. -/
public theorem isP_game_iff (S : Finset ℕ) (start n : ℕ) :
    IsP (game S start) n ↔ ∀ s ∈ S, 0 < s → s ≤ n → ¬ IsP (game S start) (n - s) := by
  rw [isP_iff]
  constructor
  · intro h s hs hpos hle
    exact h (n - s) (mem_game_moves.mpr ⟨s, hs, hpos, hle, rfl⟩)
  · intro h q hq
    obtain ⟨s, hs, hpos, hle, rfl⟩ := mem_game_moves.mp hq
    exact h s hs hpos hle

/-- A max-symmetric set with maximum `m` contains `m`, consists of positive sizes at most
`m`, and is closed under reflection `s ↦ m - s` for sizes strictly between `0` and `m`. -/
@[expose] public def IsMaxSymmetric (S : Finset ℕ) (m : ℕ) : Prop :=
  m ∈ S ∧ (∀ s ∈ S, 0 < s ∧ s ≤ m) ∧
    ∀ s : ℕ, 0 < s → s ≤ m → m - s ∈ S → s ∈ S

/-- For a max-symmetric set, a positive size strictly less than its maximum belongs to
the set if and only if its reflection does. -/
public theorem IsMaxSymmetric.mem_iff_sub_mem {S : Finset ℕ} {m s : ℕ}
    (hS : IsMaxSymmetric S m) (hs : 0 < s) (hsm : s < m) :
    s ∈ S ↔ m - s ∈ S := by
  refine ⟨fun h => hS.2.2 (m - s) (by omega) (by omega) ?_, hS.2.2 s hs hsm.le⟩
  rwa [show m - (m - s) = s by omega]

-- Max-symmetry allows the recursion to run in the direction of increasing heap sizes.
private theorem isP_game_iff_add {S : Finset ℕ} {m : ℕ} (hS : IsMaxSymmetric S m)
    (start n : ℕ) :
    IsP (game S start) n ↔ ∀ s ∈ S, ¬ IsP (game S start) (n + s) := by
  constructor
  · intro hn s hs hnext
    have hpos := (hS.2.1 s hs).1
    exact (isP_game_iff S start (n + s)).mp hnext s hs hpos (by omega)
      (by simpa only [Nat.add_sub_cancel] using hn)
  · intro hnext
    by_contra hn
    have hm := hS.1
    have hwin := hnext m hm
    rw [isP_game_iff] at hwin
    push Not at hwin
    obtain ⟨t, ht, _, _, hlose⟩ := hwin
    obtain ⟨htpos, htle⟩ := hS.2.1 t ht
    by_cases htm : t = m
    · subst t
      exact hn (by simpa only [Nat.add_sub_cancel] using hlose)
    · have hc := (hS.mem_iff_sub_mem htpos (lt_of_le_of_ne htle htm)).mp ht
      exact hnext (m - t) hc (by rwa [show n + (m - t) = (n + m) - t by omega])

/-- **Flammenkamp's theorem.** The losing positions of a max-symmetric subtraction game
repeat with a positive period from heap size zero. -/
public theorem IsMaxSymmetric.periodic_isP {S : Finset ℕ} {m : ℕ}
    (hS : IsMaxSymmetric S m) (start : ℕ) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (IsP (game S start)) p := by
  classical
  let P : ℕ → Prop := IsP (game S start)
  -- Two windows of length `m` have the same outcome at each offset.
  let state (n : ℕ) (i : Fin m) : Bool := decide (P (n + i.val))
  obtain ⟨u, v, huv, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  obtain ⟨a, b, hab, hstate⟩ : ∃ a b : ℕ, a < b ∧ state a = state b := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, heq.symm⟩
  -- Ordinary outcome recursion extends the matching windows forwards.
  have hforward (k : ℕ) : P (a + k) = P (b + k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < m
      · have hi := congrFun hstate (⟨k, hk⟩ : Fin m)
        apply propext
        simpa only [state, decide_eq_decide] using hi
      · apply propext
        dsimp only [P]
        rw [isP_game_iff S start (a + k), isP_game_iff S start (b + k)]
        refine forall_congr' fun s => ?_
        by_cases hs : s ∈ S
        · obtain ⟨hpos, hle⟩ := hS.2.1 s hs
          have ha : a + k - s = a + (k - s) := by omega
          have hb : b + k - s = b + (k - s) := by omega
          have hind := ih (k - s) (by omega)
          change IsP (game S start) (a + (k - s)) = IsP (game S start) (b + (k - s)) at hind
          simp only [hs, hpos, show s ≤ a + k by omega, show s ≤ b + k by omega, true_implies,
            ha, hb, hind]
        · simp [hs]
  let p := b - a
  have htail (n : ℕ) (hn : a ≤ n) : P (n + p) = P n := by
    have h := hforward (n - a)
    rw [show a + (n - a) = n by omega, show b + (n - a) = n + p by dsimp [p]; omega] at h
    exact h.symm
  -- The reverse recursion extends the period backwards to heap size zero.
  have hprefix (d : ℕ) : d ≤ a → P (a - d + p) = P (a - d) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      apply propext
      dsimp only [P]
      rw [isP_game_iff_add hS start (a - d + p), isP_game_iff_add hS start (a - d)]
      refine forall_congr' fun s => ?_
      by_cases hs : s ∈ S
      · have hpos := (hS.2.1 s hs).1
        have hfuture : P (a - d + s + p) = P (a - d + s) := by
          by_cases h : a ≤ a - d + s
          · exact htail _ h
          · have he : a - (a - (a - d + s)) = a - d + s := by omega
            simpa only [he] using ih (a - (a - d + s)) (by omega) (by omega)
        change IsP (game S start) _ = IsP (game S start) _ at hfuture
        rw [show a - d + p + s = a - d + s + p by omega, hfuture]
      · simp [hs]
  refine ⟨p, by dsimp [p]; omega, fun n => ?_⟩
  by_cases hn : a ≤ n
  · exact htail n hn
  · simpa only [show a - (a - n) = n by omega] using hprefix (a - n) (by omega)

end MetaMathlibExt.SpragueGrundy.SubtractionGame
