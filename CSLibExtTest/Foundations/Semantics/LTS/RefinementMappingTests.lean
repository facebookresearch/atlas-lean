/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.RefinementMapping

/-! # Regression tests for refinement mappings -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.RefinementMapping

open Cslib

-- Concrete counter with hidden phase: internal `(n, false) → (n, true)`,
-- visible `(n, true) → (n + 1, false)`.
private def nextC (s t : ℕ × Bool) : Prop :=
  (s.2 = false ∧ t.1 = s.1 ∧ t.2 = true) ∨
    (s.2 = true ∧ t.1 = s.1 + 1 ∧ t.2 = false)

/-- Abstract counter step: successor. The counter never wraps because `ℕ`
has no overflow. -/
private def nextA (m n : ℕ) : Prop := n = m + 1

-- The refinement map forgets the hidden phase.
private def countMap : ℕ × Bool → ℕ := Prod.fst

private def initC : Set (ℕ × Bool) := {(0, false)}

private def initA : Set ℕ := {0}

-- Step condition: internal steps collapse (equality branch), visible steps
-- map to abstract successor steps.
private theorem count_step (s t : ℕ × Bool) (h : nextC s t) :
    nextA (countMap s) (countMap t) ∨ countMap t = countMap s := by
  unfold nextC at h
  rcases h with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
  · exact Or.inr hm
  · exact Or.inl hm

private theorem count_init (s : ℕ × Bool) (hs : s ∈ initC) :
    countMap s ∈ initA := by
  obtain rfl : s = (0, false) := hs
  rfl

-- The total refinement map as a `RefinementMapping` over `Set.univ`.
private def countRefine
    : LTS.RefinementMapping nextC nextA initC initA Set.univ where
  mapState s := countMap s.1
  initial_mem _ _ := Set.mem_univ _
  initial_map _ hs := count_init _ hs
  step_mem _ _ := Set.mem_univ _
  step_or_eq _ h := count_step _ _ h

-- The exhibited concrete behavior: `σ i = (i / 2, decide (i % 2 = 1))`.
private def sigma : ωSequence (ℕ × Bool) :=
  ⟨fun i => (i / 2, decide (i % 2 = 1))⟩

private theorem sigma_step (i : ℕ) :
    nextC (i / 2, decide (i % 2 = 1))
      ((i + 1) / 2, decide ((i + 1) % 2 = 1)) := by
  unfold nextC
  by_cases h : i % 2 = 1
  · exact Or.inr ⟨decide_eq_true h, by omega, decide_eq_false (by omega)⟩
  · exact Or.inl ⟨decide_eq_false h, by omega, decide_eq_true (by omega)⟩

private theorem sigma_behavior : LTS.MachineBehavior nextC initC sigma := by
  refine ⟨?_, fun i => Or.inl ?_⟩
  · change (0 / 2, decide (0 % 2 = 1)) ∈ initC
    simp only [initC, Set.mem_singleton_iff]
    decide
  · change nextC (i / 2, decide (i % 2 = 1))
      ((i + 1) / 2, decide ((i + 1) % 2 = 1))
    exact sigma_step i

-- Distinct reachable hidden states with the same abstract count.
private theorem hidden_pair :
    sigma 0 = (0, false) ∧
      sigma 1 = (0, true) ∧
        countMap (sigma 0) = countMap (sigma 1) ∧ sigma 0 ≠ sigma 1 := by
  have h0 : sigma 0 = (0, false) := by decide
  have h1 : sigma 1 = (0, true) := by decide
  exact ⟨h0, h1, by decide, by decide⟩

-- The pointwise image is the abstract `i / 2` behavior, via soundness.
private def tau : ωSequence ℕ := ⟨fun i => i / 2⟩

private theorem sigma_image : LTS.MachineBehavior nextA initA tau := by
  have hmap := LTS.refmap_sound_total countMap count_init
    (fun h => count_step _ _ h) sigma_behavior
  have heq : tau = ⟨fun i => countMap (sigma i)⟩ :=
    ωSequence.ext fun i => rfl
  rw [heq]
  exact hmap

-- Observed-behavior inclusion with `obsC = Prod.fst`, `obsA = id`.
private theorem count_observed {cseq : ωSequence (ℕ × Bool)}
    (h : LTS.MachineBehavior nextC initC cseq) :
    ∃ aseq, LTS.MachineBehavior nextA initA aseq ∧
      ∀ i, id (aseq i) = Prod.fst (cseq i) :=
  countRefine.observed_inclusion Prod.fst id (fun _ _ => rfl) h

-- Deadlock machine: no steps; the constant sequence is a behavior of stutters.
private def deadNext : ℕ → ℕ → Prop := fun _ _ => False

private def deadInit : Set ℕ := {0}

private theorem deadlock_const :
    LTS.MachineBehavior deadNext deadInit (ωSequence.const 0) ∧
      LTS.MachineBehavior deadNext deadInit
        ⟨fun i => id ((ωSequence.const 0) i)⟩ := by
  have hbeh : LTS.MachineBehavior deadNext deadInit (ωSequence.const 0) :=
    ⟨rfl, fun _ => Or.inr rfl⟩
  refine ⟨hbeh, ?_⟩
  exact LTS.refmap_sound_total id (fun _ hs => hs) (fun h => False.elim h) hbeh

-- Stutter-forever is a behavior even though a step is enabled: no progress.
private theorem stutter_no_progress :
    LTS.MachineBehavior nextC initC (ωSequence.const (0, false)) ∧
      nextC (0, false) (0, true) :=
  ⟨⟨rfl, fun _ => Or.inr rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩

-- Strictness control: the internal step collapses while the abstract has no
-- self-step, so the equality branch is needed.
private theorem no_strict_step :
    nextC (0, false) (0, true) ∧
      ¬nextA (countMap (0, false)) (countMap (0, true)) ∧
        countMap (0, true) = countMap (0, false) := by
  refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_, rfl⟩
  change ¬(0 : ℕ) = 0 + 1
  decide

#print axioms sigma_image
#print axioms count_observed
#print axioms deadlock_const

end CSLibExtTest.Foundations.Semantics.LTS.RefinementMapping
