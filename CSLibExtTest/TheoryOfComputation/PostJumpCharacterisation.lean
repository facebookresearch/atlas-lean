/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PostJumpCharacterisation

/-!
# Tests for Post's theorem on `Δₙ₊₁` sets and the jump

Both directions are exercised. At `n = 0`, `Δ₁` is the class of computable
sets. At `n = 1`, the halting set is reducible to the first jump, the first
jump and its complement lie in `Δ₂`, and the first jump is neither computable
nor in `Δ₁`.
-/

open Cslib.PostJumpCharacterisationWanted Cslib.Decidability

namespace CSLibExtTest.TheoryOfComputation.PostJumpCharacterisation

/-- The empty set is computable. -/
theorem computablePred_empty : ComputablePred (fun _ : ℕ ↦ False) :=
  ComputablePred.computable_iff.2 ⟨fun _ ↦ false, Computable.const false, by
    funext
    simp⟩

/-- Forward direction at `n = 0`: every `Δ₁` set is computable. -/
example {P : ℕ → Prop} (h : IsDelta 1 P) : ComputablePred P :=
  ComputablePred.of_turingReducible (post_jump.1 h) computablePred_empty

/-- Backward direction at `n = 0`: every computable set is in `Δ₁`. -/
example {P : ℕ → Prop} (h : ComputablePred P) : IsDelta 1 P :=
  post_jump.2 (computablePred_iff_partrec_charFun.1 h).turingReducible

/-- Backward direction at `n = 1`: the first jump of the empty set is in `Δ₂`. -/
theorem isDelta_two_jump : IsDelta 2 (Jump (fun _ ↦ False)) :=
  post_jump.2 (turingReduciblePred_refl _)

/-- Backward direction at `n = 1`: so is its complement. -/
example : IsDelta 2 (fun n ↦ ¬Jump (fun _ ↦ False) n) :=
  post_jump.2 (turingEquivalent_charFun_not _).1

/-- Forward direction at `n = 1`: the halting set of partial recursive codes, which is
recursively enumerable and hence in `Δ₂`, is reducible to the first jump. -/
theorem haltingSet_reducible_jump :
    TuringReduciblePred haltingSet (Jump^[1] (fun _ ↦ False)) := by
  have hre : REPred haltingSet :=
    Partrec.comp (ComputablePred.halting_problem_re 0) (Computable.ofNat _)
  exact post_jump.1 (sigma_pi_subset_delta_succ (Or.inl (sigma_one_eq_re.2 hre)))

/-- The first jump of the empty set is not computable. -/
theorem not_computablePred_jump : ¬ComputablePred (Jump (fun _ ↦ False)) := fun h ↦
  not_computablePred_haltingSet (ComputablePred.of_turingReducible haltingSet_reducible_jump h)

/-- The first jump lies in `Δ₂` but not in `Δ₁`. -/
example : IsDelta 2 (Jump (fun _ ↦ False)) ∧ ¬IsDelta 1 (Jump (fun _ ↦ False)) :=
  ⟨isDelta_two_jump, fun h ↦ not_computablePred_jump
    (ComputablePred.of_turingReducible (post_jump.1 h) computablePred_empty)⟩

/-- Forward direction at every level: a `Σₙ` set is reducible to the `n`-th jump. -/
example {n : ℕ} {P : ℕ → Prop} (h : IsSigma n P) :
    TuringReduciblePred P (Jump^[n] (fun _ ↦ False)) :=
  post_jump.1 (sigma_pi_subset_delta_succ (Or.inl h))

end CSLibExtTest.TheoryOfComputation.PostJumpCharacterisation
