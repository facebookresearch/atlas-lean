/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic

/-!
# Local rules for one-sided streams

An operator that commutes with deletion of the first entry and reads at most `r` steps
beyond the current index has a unique sliding-window rule of width `r + 1`. In particular,
causality with no lookahead forces a pointwise rule. Strict causality forces the same
constant output at every index, independent of the input. Commuting with deletion is
stronger than realizing a delay with a separately initialized register.
-/

@[expose] public section

namespace ControlTheory

variable {A B : Type*}

/-- Drop the first `n` entries of a one-sided stream. -/
def streamDrop (n : ℕ) (s : ℕ → A) : ℕ → A := fun k => s (n + k)

/-- An output at time `n` depends only on the prefix ending at `n + r`, inclusive. -/
def HasStreamLookahead (F : (ℕ → A) → ℕ → B) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (s t : ℕ → A), (∀ k ≤ n + r, s k = t k) → F s n = F t n

/-- The window beginning at time `n`, including the current entry and `r` more entries. -/
def streamWindow (r n : ℕ) (s : ℕ → A) : Fin (r + 1) → A :=
  fun i => s (n + i.val)

private def extendWindow {r : ℕ} (w : Fin (r + 1) → A) : ℕ → A :=
  fun k => w ⟨min k r, Nat.lt_succ_of_le (Nat.min_le_right k r)⟩

private theorem window_extend {r : ℕ} (w : Fin (r + 1) → A) :
    streamWindow r 0 (extendWindow w) = w := by
  funext i
  have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
  apply congrArg w
  exact Fin.ext (by simp [Nat.min_eq_left hi])

private theorem streamDrop_zero (s : ℕ → A) : streamDrop 0 s = s := by
  funext k
  exact congrArg s (Nat.zero_add k)

private theorem streamDrop_succ (s : ℕ → A) (n : ℕ) :
    streamDrop (n + 1) s = streamDrop 1 (streamDrop n s) := by
  funext k
  exact congrArg s (Nat.add_assoc n 1 k)

/-- Commuting with the one-step deletion implies commuting with every prefix deletion. -/
theorem streamDrop_commutes {F : (ℕ → A) → ℕ → B}
    (shift : ∀ s, F (streamDrop 1 s) = streamDrop 1 (F s)) (n : ℕ) (s : ℕ → A) :
    F (streamDrop n s) = streamDrop n (F s) := by
  induction n with
  | zero => rw [streamDrop_zero s, streamDrop_zero (F s)]
  | succ n ih =>
    rw [streamDrop_succ s n, shift, ih, ← streamDrop_succ (F s) n]

/-- Shift commutation and bounded lookahead are equivalent to having a unique local rule.
The proof extends each finite window by repeating its last entry, so no default input value
or nonempty input alphabet is needed. -/
theorem streamLookahead_iff_unique_window_rule (F : (ℕ → A) → ℕ → B) (r : ℕ) :
    ((∀ s, F (streamDrop 1 s) = streamDrop 1 (F s)) ∧ HasStreamLookahead F r) ↔
      ∃! rule : (Fin (r + 1) → A) → B, ∀ s n, F s n = rule (streamWindow r n s) := by
  constructor
  · rintro ⟨shift, causal⟩
    let rule (w : Fin (r + 1) → A) := F (extendWindow w) 0
    refine ⟨rule, ?_, ?_⟩
    · intro s n
      have hshift : F (streamDrop n s) 0 = F s n := by
        simpa only [streamDrop, Nat.add_zero] using congrFun (streamDrop_commutes shift n s) 0
      rw [← hshift]
      apply causal 0
      intro k hk
      have hkr : k ≤ r := by simpa only [Nat.zero_add] using hk
      simp only [streamDrop, extendWindow, streamWindow, Nat.min_eq_left hkr]
    · intro other h
      funext w
      have he := h (extendWindow w) 0
      rw [window_extend] at he
      exact he.symm
  · rintro ⟨rule, h, _⟩
    constructor
    · intro s
      funext n
      change F (streamDrop 1 s) n = F s (1 + n)
      rw [h, h]
      apply congrArg rule
      funext i
      exact congrArg s (Nat.add_assoc 1 n i.val).symm
    · intro n s t hprefix
      rw [h, h]
      apply congrArg rule
      funext i
      exact hprefix (n + i.val) (Nat.add_le_add_left (Nat.lt_succ_iff.mp i.isLt) n)

/-- With zero lookahead, shift commutation forces the same pointwise rule at all times. -/
theorem exists_pointwise_rule_of_streamLookahead_zero {F : (ℕ → A) → ℕ → B}
    (shift : ∀ s, F (streamDrop 1 s) = streamDrop 1 (F s)) (causal : HasStreamLookahead F 0) :
    ∃ f : A → B, ∀ s n, F s n = f (s n) := by
  obtain ⟨rule, h, _⟩ := (streamLookahead_iff_unique_window_rule F 0).mp ⟨shift, causal⟩
  refine ⟨fun a => rule (fun _ => a), fun s n => (h s n).trans ?_⟩
  apply congrArg rule
  funext i
  have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
  subst i
  simp only [streamWindow, Fin.val_zero, Nat.add_zero]

/-- Strict dependence on past entries and shift commutation force one output value at
all times for all streams. The initial value on a supplied stream gives that constant. -/
theorem stream_eq_const_of_strict_lookback {F : (ℕ → A) → ℕ → B}
    (shift : ∀ s, F (streamDrop 1 s) = streamDrop 1 (F s))
    (past : ∀ (n : ℕ) (s t : ℕ → A), (∀ k < n, s k = t k) → F s n = F t n)
    (seed s : ℕ → A) (n : ℕ) : F s n = F seed 0 := by
  have hs : F (streamDrop n s) 0 = F s n := by
    simpa only [streamDrop, Nat.add_zero] using congrFun (streamDrop_commutes shift n s) 0
  exact hs.symm.trans (past 0 (streamDrop n s) seed (fun k hk => (Nat.not_lt_zero k hk).elim))

end ControlTheory
