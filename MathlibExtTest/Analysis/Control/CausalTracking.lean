/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.CausalTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Control

open MathlibExt.Analysis.Control Finset

private def obs (x : Bool) (n : ℕ) := if n < 2 then false else x
private def low (r : ℝ) (x : Bool) (t : ℕ) := if x = true ∧ t = 2 then 4 - r else -10
private def high (r : ℝ) (x : Bool) (s : ℕ) := if x = false ∧ s = 3 then -4 + r else 10

-- The histories coincide through time one. From that shared output there is
-- one step to the high target and two to the low target, leaving a gap of five.
example (r : ℝ) : (∃ F, CausalTrack obs (low r) (high r) (fun _ _ => -1) (fun _ _ => 1) F) ↔
    5 / 2 ≤ r := by
  have unitStep : ∀ _x : Bool, ∀ _i : ℕ, (-1 : ℝ) ≤ 1 := by intros; norm_num
  have known : ∀ x y i, CommonPast obs x y (i + 1) →
      (-1 : ℝ) = -1 ∧ (1 : ℝ) = 1 := by intros; exact ⟨rfl, rfl⟩
  constructor
  · intro h
    obtain ⟨f, g, hf, hg, same⟩ := (causalTrack_iff_pairs (a := fun _ _ => -1)
      (b := fun _ _ => 1) unitStep known (low r) (high r)).1 h true false
    have e := same 1 (fun j hj => by simp [obs, show j < 2 by omega])
    have hl := (hf 2).1.1
    have hu := (hg 3).1.2
    simp [low] at hl
    simp [high] at hu
    linarith only [hl, hu, e, (hf 1).2.2, (hg 1).2.1, (hg 2).2.1]
  · intro hr
    have best := (isLeast_causalTrack_iff (a := fun _ _ => -1) (b := fun _ _ => 1)
      unitStep known (low r) (high r)).2 (by
        intro x y s t k hs ht h
        have hks : (k : ℝ) ≤ s := by exact_mod_cast hs
        have hkt : (k : ℝ) ≤ t := by exact_mod_cast ht
        simp only [sum_const, card_range, nsmul_eq_mul, low, high]
        split <;> split
        · next hy hx =>
            have hk : k ≤ 1 := by
              by_contra! hk
              have he := h 2 hk
              simp [obs, hx.1, hy.1] at he
            have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
            rw [hy.2, hx.2]
            push_cast
            linarith
        all_goals linarith)
    exact ⟨_, best.1⟩

-- With hidden step limits the two-scenario principle fails. The three
-- requirements are: start at zero, reach one, and never increase.
private def L (x : Fin 3) (t : ℕ) : ℝ := if x = 1 ∧ t = 1 then 1 else 0
private def U (x : Fin 3) (t : ℕ) : ℝ := if x = 0 ∧ t = 0 then 0 else 1
private def cap (x : Fin 3) (_ : ℕ) : ℝ := if x = 2 then 0 else 1

example : (∀ x y : Fin 3, ∃ f, TracksBands (L x) (U x) (fun _ => 0) (cap x) f ∧
    TracksBands (L y) (U y) (fun _ => 0) (cap y) f) ∧
    ¬ ∃ F, CausalTrack (fun _ _ => ()) L U (fun _ _ => 0) cap F := by
  constructor
  · have one (x : Fin 3) (h : x ≠ 0) : TracksBands (L x) (U x) (fun _ => 0) (cap x)
        (fun _ => 1) := by
      intro t
      simp [L, U, cap, h]
      split_ifs <;> norm_num
    have zero (x : Fin 3) (h : x ≠ 1) : TracksBands (L x) (U x) (fun _ => 0) (cap x)
        (fun _ => 0) := by
      intro t
      simp [L, U, cap, h]
      split_ifs <;> norm_num
    have rise (x : Fin 3) (h : x ≠ 2) : TracksBands (L x) (U x) (fun _ => 0) (cap x)
        (fun t => if t = 0 then 0 else 1) := by
      rintro (_ | t)
      · simp [L, U, cap, h]; split_ifs <;> norm_num
      · simp [L, U, cap, h]; split_ifs <;> norm_num
    intro x y
    by_cases h : x ≠ 0 ∧ y ≠ 0
    · exact ⟨_, one x h.1, one y h.2⟩
    by_cases g : x ≠ 1 ∧ y ≠ 1
    · exact ⟨_, zero x g.1, zero y g.2⟩
    exact ⟨_, rise x (by omega), rise y (by omega)⟩
  · rintro ⟨F, hf, same⟩
    have start := (hf 0 0).1.2
    have finish := (hf 1 1).1.1
    have step := (hf 2 0).2.2
    norm_num [U, L, cap] at start finish step
    linarith only [start, finish, step, same 0 2 0 (fun _ _ => rfl), same 1 2 1 (fun _ _ => rfl)]

end MathlibExtTest.Analysis.Control
