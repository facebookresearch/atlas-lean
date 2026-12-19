/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.TokenRings
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

namespace Cslib.ReactiveSynthesis

open Cslib.LTL

/-! Index terms are read modulo the ring size, and quantifier prefixes alternate. -/

-- `x + 1` at `x = 2` in a ring of size 3 is `0`, and `x - 1` at `x = 0` is `2`.
example : (⟨0, 1⟩ : IndexTerm 1).eval (fun _ => (2 : Fin 3)) = 0 := by decide
example : (⟨0, -1⟩ : IndexTerm 1).eval (fun _ => (0 : Fin 3)) = 2 := by decide

-- `∀ x₀ ∃ x₁. x₁ = x₀ + 1` holds in a ring of size 3; `∃ x₀ ∀ x₁. x₁ = x₀` does not.
example : Quantifier.PrefixHolds (n := 3) [.all, .ex]
    (fun ν => (⟨1, 0⟩ : IndexTerm 2).eval ν = (⟨0, 1⟩ : IndexTerm 2).eval ν) := by
  simp only [Quantifier.PrefixHolds]
  decide
example : ¬ Quantifier.PrefixHolds (n := 3) [.ex, .all]
    (fun ν => (⟨1, 0⟩ : IndexTerm 2).eval ν = (⟨0, 0⟩ : IndexTerm 2).eval ν) := by
  simp only [Quantifier.PrefixHolds]
  decide

-- The equality atom of indexed LTL compares the values of index terms.
example (σ : Set (Bool × Fin 3)) :
    IndexedAtom.Holds (Name := Bool) ![(1 : Fin 3), 2] σ (.eq ⟨0, 1⟩ ⟨1, 0⟩) := by
  simp only [IndexedAtom.Holds]
  decide

-- The guard of form (c) makes `∀ i ≠ j. ⊥` hold exactly in the rings of size at most 1.
example (w : ωSequence (Set (Bool × Fin 1))) :
    (ParamSpec.forallNe (Name := Bool) .bot).Satisfies w := by
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst this
  simp [ParamSpec.forallNe, Quantifier.PrefixHolds, Word.Satisfies.imp_iff,
    Word.Satisfies.not_iff, Word.Satisfies.atom_iff, IndexedAtom.Holds, IndexTerm.eval]

example (w : ωSequence (Set (Bool × Fin 2))) :
    ¬ (ParamSpec.forallNe (Name := Bool) .bot).Satisfies w := by
  intro h
  have h01 := h 0 1
  simp [ParamSpec.forallNe, Quantifier.PrefixHolds, Word.Satisfies.imp_iff, IndexedAtom.Holds,
    IndexTerm.eval, Formula.map, Formula.bot, Word.Satisfies] at h01

/-! A parameterized token ring with the scheduling input and two outputs, one of them `send`. -/

/-- One environment name `s` (scheduling) and two system outputs, `true` (`send`) and `false`. -/
def testRing : ParamTokenRing Unit Bool where
  sched := ()
  envIn := Set.univ
  sched_mem_envIn := trivial
  send := true

-- Process `0` of `Π(3)` reads the token output of process `2`, its predecessor modulo `3`.
example : ((.inr true, 2) : (Unit ⊕ Bool) × Fin 3) ∈ (testRing.ring 3).inputs 0 :=
  ⟨none, rfl⟩

-- It does not read the token output of process `1`, nor the outputs of process `2` other
-- than `send`.
example : ((.inr true, 1) : (Unit ⊕ Bool) × Fin 3) ∉ (testRing.ring 3).inputs 0 := by
  rintro ⟨_ | a, h⟩ <;> simp [ParamTokenRing.inCopy] at h
  exact absurd h (by decide)

example : ((.inr false, 2) : (Unit ⊕ Bool) × Fin 3) ∉ (testRing.ring 3).inputs 0 := by
  rintro ⟨_ | a, h⟩ <;> simp [ParamTokenRing.inCopy, testRing] at h

-- The scheduling variable `s₁` is an environment output, not an output of a system process.
example : ((.inl (), 1) : (Unit ⊕ Bool) × Fin 3) ∈ (testRing.ring 3).outputs none :=
  ⟨(), rfl⟩
example (i : Fin 3) :
    ((.inl (), 1) : (Unit ⊕ Bool) × Fin 3) ∉ (testRing.ring 3).outputs (some i) := by
  rintro ⟨o, h⟩
  simp [ParamTokenRing.outCopy] at h

/-! Implementations, copies and runs. -/

/-- An implementation with one state that always raises `send`. -/
def alwaysSend : Implementation Unit (Option testRing.envIn) Bool where
  step _ _ := ()
  out _ := {true}
  start := ()

example : alwaysSend.KeepsState testRing.schedIn := fun _ _ _ => rfl
example : alwaysSend.IsFinite := inferInstanceAs (Finite Unit)

/-- The copy of `alwaysSend` at process `i` raises `sendᵢ`. -/
theorem send_mem_label_alwaysSend (n : ℕ) (i : Fin n) :
    ((.inr true, i) : (Unit ⊕ Bool) × Fin n) ∈ (testRing.ring n).toArchitecture.label
      ((testRing.copies n).copy alwaysSend) (fun _ => ()) :=
  Set.mem_iUnion.mpr ⟨i, ⟨(.inr true, i), ⟨true, rfl⟩⟩, ⟨true, rfl, rfl⟩, rfl⟩

-- It raises no other output.
example : ((.inr false, 1) : (Unit ⊕ Bool) × Fin 2) ∉ (testRing.ring 2).toArchitecture.label
    ((testRing.copies 2).copy alwaysSend) (fun _ => ()) := by
  simp [Architecture.label, IsoCopies.copy, alwaysSend, ParamTokenRing.copies,
    ParamTokenRing.outCopy]

-- In `Π(2)`, a step that schedules the successor of the holder `0`, which raises `send₀`,
-- also schedules `0`: it is a token-passing step.
example : (testRing.ring 2).Admissible ((testRing.copies 2).copy alwaysSend) (fun _ => ()) 0
    {(.inl (), 0), (.inl (), 1)} := by
  refine ⟨1, fun i => ?_⟩
  change ((.inl (), i) : (Unit ⊕ Bool) × Fin 2) ∈ _ ↔ _
  fin_cases i
  · exact ⟨fun _ => Or.inr ⟨rfl, send_mem_label_alwaysSend 2 0, by decide⟩,
      fun _ => Set.mem_insert _ _⟩
  · simp

-- A run of `Π(2)` exists: the environment always schedules the holder `0`.
example : (testRing.ring 2).IsRun ((testRing.copies 2).copy alwaysSend) (fun _ _ => ())
    (fun _ => 0) (fun _ => {(.inl (), 0)}) := by
  refine ⟨rfl, rfl, fun _ v hv => ⟨(), by rw [hv]⟩, fun _ => ⟨0, fun i => ?_⟩, fun _ => rfl,
    fun _ h => ?_, fun _ _ => rfl⟩
  · change (.inl (), i) ∈ ({(.inl (), 0)} : Set ((Unit ⊕ Bool) × Fin 2)) ↔ _
    fin_cases i <;> simp
  · exact absurd h.2 (by simp; decide)

-- `alwaysSend` has fair token passing in every ring: under a fair schedule, the successor of a
-- holder that keeps the token is eventually scheduled, which passes the token.
example : testRing.FairTokenPassing alwaysSend := by
  intro n x h e hrun hfair
  by_contra hno
  rw [Filter.not_frequently, Filter.eventually_atTop] at hno
  obtain ⟨N, hN⟩ := hno
  have hconst : ∀ t, N ≤ t → h t = h N := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hrun.holder_keep t (hN t ht), ih]
  obtain ⟨t, ht, hs⟩ := Filter.frequently_atTop.mp (hfair (finRotate n (h N))) N
  refine hN t ht ⟨?_, ?_⟩
  · have : x t = fun _ => () := funext fun _ => rfl
    rw [this]
    exact send_mem_label_alwaysSend n (h t)
  · rw [hconst t ht]
    exact hs

-- `⊤` is isomorphically realizable in `Π(2)` and parameterized realizable, and the synchronous
-- notion holds for the copies of `Π(2)` as well.
example : testRing.IsomorphicallyRealizableAt 2 .top :=
  ⟨Unit, alwaysSend, fun _ _ _ => rfl, fun _ _ _ _ => trivial⟩

example : testRing.ParameterizedRealizable (.forallOne .top) := by
  refine ⟨Unit, alwaysSend, fun _ _ _ => rfl, fun n x h e _ i => ?_⟩
  exact trivial

example : (testRing.copies 2).IsomorphicallyRealizable .top :=
  ⟨Unit, alwaysSend, fun _ _ _ => trivial⟩

-- `⊥` is not isomorphically realizable in `Π(1)`: every implementation has a run there, which
-- schedules the only process at every step.
example : ¬ testRing.IsomorphicallyRealizableAt 1 .bot := by
  rintro ⟨S, M, -, hM⟩
  let x : ℕ → Fin 1 → S := fun t => Nat.rec (fun i => ((testRing.copies 1).copy M i).start)
    (fun t xt => (testRing.ring 1).step ((testRing.copies 1).copy M) xt 0 {(.inl (), 0)}) t
  have hrun : (testRing.ring 1).IsRun ((testRing.copies 1).copy M) x (fun _ => 0)
      (fun _ => {(.inl (), 0)}) := by
    refine ⟨rfl, rfl, fun _ v hv => ⟨(), by rw [hv]⟩, fun _ => ⟨0, fun i => ?_⟩, fun _ => rfl,
      fun _ _ => Subsingleton.elim _ _, fun _ _ => rfl⟩
    change (.inl (), i) ∈ ({(.inl (), 0)} : Set ((Unit ⊕ Bool) × Fin 1)) ↔ _
    simp [Subsingleton.elim i 0]
  exact (Word.Satisfies.bot_iff).mp (hM x _ _ hrun)

end Cslib.ReactiveSynthesis
