/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Semantics.FLTS.SyncTrace
public import Mathlib.Order.Nat

@[expose] public section

namespace Cslib.FLTS.SynchronizingAutomataWanted

/-- A word resets an automaton to `s` when every starting state reaches `s`. -/
def ResetsTo {n k : ℕ} (A : FLTS (Fin n) (Fin k)) (w : List (Fin k))
    (s : Fin n) : Prop :=
  ∀ q : Fin n, A.mtr q w = s

/-- On a nonempty state space, a synchronizing trace has a reset target. -/
theorem isSyncTrace_iff_exists_resetsTo {n k : ℕ} (A : FLTS (Fin n) (Fin k))
    (hn : 0 < n) (w : List (Fin k)) :
    A.IsSyncTrace w ↔ ∃ s : Fin n, ResetsTo A w s := by
  constructor
  · intro h
    exact ⟨A.mtr ⟨0, hn⟩ w, fun q => h q ⟨0, hn⟩⟩
  · rintro ⟨s, hs⟩ q₁ q₂
    exact (hs q₁).trans (hs q₂).symm

/-- Synchronization means that one word resets all starting states to one target. -/
theorem hasSyncTrace_iff_exists_resetsTo {n k : ℕ} (A : FLTS (Fin n) (Fin k))
    (hn : 0 < n) :
    A.HasSyncTrace ↔ ∃ (w : List (Fin k)) (s : Fin n), ResetsTo A w s := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ := (isSyncTrace_iff_exists_resetsTo A hn w).mp hw
    exact ⟨w, s, hs⟩
  · rintro ⟨w, s, hs⟩
    exact ⟨w, (isSyncTrace_iff_exists_resetsTo A hn w).mpr ⟨s, hs⟩⟩

/-- The reset threshold is the least length of a reset word. -/
noncomputable def resetThreshold {n k : ℕ} (A : FLTS (Fin n) (Fin k))
    (hn : 0 < n) (hA : A.HasSyncTrace) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, ∃ (w : List (Fin k)) (s : Fin n),
      ResetsTo A w s ∧ w.length = m from by
    obtain ⟨w, s, hs⟩ := (hasSyncTrace_iff_exists_resetsTo A hn).mp hA
    exact ⟨w.length, w, s, hs, rfl⟩)

/-- The reset threshold is attained and no reset word is shorter. -/
theorem resetThreshold_isLeast {n k : ℕ} (A : FLTS (Fin n) (Fin k))
    (hn : 0 < n) (hA : A.HasSyncTrace) :
    IsLeast {m : ℕ | ∃ (w : List (Fin k)) (s : Fin n),
      ResetsTo A w s ∧ w.length = m} (resetThreshold A hn hA) := by
  classical
  exact Nat.isLeast_find _

/-- **Synchronizing automata and reset words.** The Černý function `C(n)` is the
maximum reset threshold among synchronizing complete deterministic finite automata
with `n` states. States and letters are represented by `Fin n` and `Fin k`, and the
total transition function is `FLTS.tr`; reading a word is `FLTS.mtr`. Synchronization
and reset words are related by `hasSyncTrace_iff_exists_resetsTo`, and the minimum
reset-word length is characterized by `resetThreshold_isLeast`.

The domain consists of positive state counts, so a reset target can exist. The
maximum ranges over all positive finite alphabet sizes, with no fixed size bound.
`IsGreatest` requires both attainment by such an automaton and an upper bound for
every such automaton.

Source: M. V. Volkov, "List of results on the Černý conjecture and reset thresholds
for synchronizing automata", arXiv:2508.15655v4 (January 2026), Section 1.2. -/
public def_wanted cernyFunction (n : ℕ) (hn : 0 < n) :
    {c : ℕ // IsGreatest
      {r : ℕ | ∃ (k : ℕ) (_ : 0 < k) (A : FLTS (Fin n) (Fin k))
        (hA : A.HasSyncTrace), resetThreshold A hn hA = r} c}

end Cslib.FLTS.SynchronizingAutomataWanted
