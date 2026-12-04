/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.ResolutionSpace

namespace ResolutionSpace.Tests

private def pos : Clause := {(0, true)}
private def neg : Clause := {(0, false)}
private def formula : List Clause := [pos, neg]

private def refute : Refutation formula where
  steps := [.download pos, .download neg, .resolve 0 pos neg, .erase pos, .erase neg]
  final := {∅}
  valid := by decide
  empty_mem := by decide

-- Different signs of the same variable contribute one variable and two literal occurrences.
example : ({pos, neg} : Configuration).variableSpace = 1 := by decide
example : ({pos, neg} : Configuration).totalSpace = 2 := by decide

-- A shared literal contributes to total space once per clause, not once per configuration.
example : ({pos, {(0, true), (1, true)}} : Configuration).totalSpace = 3 := by decide
example : ({pos, {(0, true), (1, true)}} : Configuration).variableSpace = 2 := by decide

-- Both signs can appear in a single clause; width counts signed literals, not variables.
example : ({{(0, true), (0, false)}} : Configuration).width = 2 := by decide
example : ({{(0, true), (0, false)}} : Configuration).variableSpace = 1 := by decide
example : ({{(0, true), (0, false)}} : Configuration).totalSpace = 2 := by decide
example : ({neg} : Configuration).variableSpace = 1 := by decide
example : ({pos, {(1, false)}} : Configuration).variableSpace = 2 := by decide
example : ({pos, {(0, true), (1, true)}} : Configuration).width = 2 := by decide

-- Empty memory and memory containing the empty clause differ in clause space, not total space.
example : (∅ : Configuration).clauseSpace = 0 := by decide
example : ({∅} : Configuration).clauseSpace = 1 := by decide
example : ({∅} : Configuration).totalSpace = 0 := by decide

-- A separate inference holds both premises and its result before either erasure.
example : refute.clauseSpace = 3 := by decide
example : refute.variableSpace = 1 := by decide
example : refute.totalSpace = 2 := by decide
example : refute.length = 3 := by decide
example : refute.TreeLike := by decide
example (σ : ℕ → Bool) : ¬ ∀ C ∈ formula, clauseSat σ C := refute.sound σ

-- Erasure removes availability even when this clause has already occurred in the proof.
example : run formula ∅ [.download pos, .download neg, .erase neg, .resolve 0 pos neg] = none := by
  decide

example : run formula ∅ [.download ∅] = none := by decide
example : run formula ∅ [.erase pos] = none := by decide
example : run formula ∅ [.download pos, .download neg, .resolve 1 pos neg] = none := by decide

-- Both premises are active here, and exactly one premise lacks the required pivot sign.
example : run formula ∅ [.download pos, .resolve 0 pos pos] = none := by decide
example : run formula ∅ [.download neg, .resolve 0 neg neg] = none := by decide

-- Repeated inferences are legal, but repeated use without erasure is not tree-like.
example : run formula ∅ [.download pos, .download neg, .resolve 0 pos neg, .resolve 0 pos neg] =
    some {pos, neg, ∅} := by decide

-- Redundant downloads of both clauses leave both uses recorded.
example : treeLikeFrom ∅ [.download pos, .download neg, .resolve 0 pos neg,
    .download pos, .download neg, .resolve 0 pos neg] = false := by decide

-- Erasing and reintroducing one premise does not reset the other one's use.
example : treeLikeFrom ∅ [.download pos, .download neg, .resolve 0 pos neg,
    .erase pos, .download pos, .resolve 0 pos neg] = false := by decide
example : treeLikeFrom ∅ [.download pos, .download neg, .resolve 0 pos neg,
    .erase neg, .download neg, .resolve 0 pos neg] = false := by decide

example : treeLikeFrom ∅ [.download pos, .download neg, .resolve 0 pos neg, .erase pos,
    .erase neg, .download pos, .download neg, .resolve 0 pos neg] = true := by decide

-- A tautological clause can legally occupy both parent slots, but that uses it twice.
private def taut : Clause := {(1, true), (1, false)}

private def selfResolve : Refutation [taut, pos, neg] where
  steps := [.download taut, .resolve 1 taut taut, .download pos, .download neg, .resolve 0 pos neg]
  final := {taut, pos, neg, ∅}
  valid := by decide
  empty_mem := by decide

example : treeLikeFrom ∅ selfResolve.steps = false := by decide

private def emptyRefutation : Refutation [∅] where
  steps := [.download ∅]
  final := {∅}
  valid := by decide
  empty_mem := by decide

-- The only nonempty configuration is the last one.
example : emptyRefutation.clauseSpace = 1 := by decide

-- A one-clause contradiction gives a finite minimum, even though its total space is zero.
example : totalSpace [∅] = 0 := by
  apply le_antisymm _ zero_le
  calc
    totalSpace [∅] ≤ (emptyRefutation.totalSpace : ℕ∞) := iInf_le _ emptyRefutation
    _ = 0 := by decide

-- An empty set of refutations gives infinity, not zero.
example : variableSpace [] = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro π
  exact (π.sound (fun _ => false) (by simp)).elim

end ResolutionSpace.Tests
