/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

/-!
# Stable models of self-negation and mutual negation

For a negative self-loop, forming the reduct makes the head true exactly when it is absent
from the proposed interpretation. Two distinct atoms under mutual default negation instead
admit two interpretations, each containing precisely one atom.

Source: M. Gelfond and V. Lifschitz, *The Stable Model Semantics for Logic Programming*,
ICLP/SLP 1988, §§2–3.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open Cslib.Algorithms.SAT.Horn

-- For a list of facts the forward-chaining operator is constant: just collect the heads.
private theorem close_facts (heads : List ℕ) :
    close (heads.map fun a ↦ [(a, true)]) ∅ = heads.toFinset := by
  have step (S : Finset ℕ) : derive (heads.map fun a ↦ [(a, true)]) S = heads.toFinset := by
    ext x
    simp [mem_derive]
  exact Finset.Subset.antisymm (close_subset (Finset.empty_subset _) (by rw [step]))
    (step _ ▸ derive_close_subset _ _)

/-- If no rule of `P` has a positive body, then `M` is a stable model of `P` exactly when `M` is
the set of heads of the rules none of whose negated atoms lies in `M`. -/
private theorem isStableModel_iff_of_empty_positive_bodies (P : StableModelExistenceInstance)
    (hP : ∀ r ∈ P, r.2.1 = []) (M : Finset ℕ) :
    IsStableModel P M ↔ M = ((P.filter fun r => r.2.2.all (· ∉ M)).map (·.1)).toFinset := by
  have : reduct P M = ((P.filter fun r => r.2.2.all (· ∉ M)).map (·.1)).map
      fun a ↦ [(a, true)] := by
    rw [reduct, List.map_map]
    refine List.map_congr_left fun r hr ↦ ?_
    simp [hP r (List.mem_of_mem_filter hr)]
  rw [IsStableModel, this, close_facts, eq_comm]

private theorem no_self (p : ℕ) : ¬ ∃ M, IsStableModel [(p, [], [p])] M := by
  rintro ⟨M, h⟩
  rw [isStableModel_iff_of_empty_positive_bodies _ (by simp)] at h
  by_cases hp : p ∈ M <;> simp [hp] at h <;> simp [h] at hp

private theorem mutual_negation (p q : ℕ) (hpq : p ≠ q) (M : Finset ℕ) :
    IsStableModel [(p, [], [q]), (q, [], [p])] M ↔ M = {p} ∨ M = {q} := by
  rw [isStableModel_iff_of_empty_positive_bodies _ (by simp)]
  by_cases hp : p ∈ M <;> by_cases hq : q ∈ M <;> simp [hp, hq] <;> aesop

/-- The program `p ← not p` has no stable model. For distinct atoms `p` and `q`, the
program `p ← not q, q ← not p` has exactly the singleton stable models `{p}` and `{q}`. -/
theorem stableModels_self_and_mutual_negation (p q : ℕ) (hpq : p ≠ q) :
    (¬ ∃ M, IsStableModel [(p, [], [p])] M) ∧
      ∀ M, IsStableModel [(p, [], [q]), (q, [], [p])] M ↔ M = {p} ∨ M = {q} :=
  ⟨no_self p, mutual_negation p q hpq⟩

/-- Over the singleton atom set `{p}`, the normal program with its only rule
`p ← not p` has no stable model. The empty candidate has the fact reduct with
least model `{p}`; the candidate `{p}` has the empty reduct with empty least model.
Thus neither candidate is the least model of its own reduct.

Sources: M. Gelfond and V. Lifschitz, "The stable model semantics for logic
programming" (1988), §§2–3, https://www.cs.utexas.edu/~vl/papers/stable.ps;
V. Lifschitz, "Foundations of logic programming" (1996), §§3.1, 3.8,
https://www.cs.utexas.edu/~vl/papers/flp.ps. -/
theorem selfNegation_no_stableModel (p : ℕ) :
    let P : StableModelExistenceInstance := [(p, [], [p])]
    (∀ M : Finset ℕ, ¬ IsStableModel P M) ∧
      reduct P ∅ = [[(p, true)]] ∧
      close (reduct P ∅) ∅ = {p} ∧
      reduct P {p} = [] ∧
      close (reduct P {p}) ∅ = ∅ := by
  intro P
  have h0 : reduct P ∅ = [[(p, true)]] := by simp [P, reduct]
  have h1 : reduct P {p} = [] := by simp [P, reduct]
  refine ⟨fun M hM => no_self p ⟨M, hM⟩, h0, ?_, h1, ?_⟩
  · rw [h0]
    simpa using close_facts [p]
  · rw [h1]
    simpa using close_facts []

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
