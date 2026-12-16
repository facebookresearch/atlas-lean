/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OSSS

@[expose] public section

/-!
# Reindexing decision trees

A decision tree over coordinates `I` can be transported along a map `iota : I → E` to a tree
over `E` by relabelling every query. The set of coordinates queried on a configuration is
the image of the original queried set under `iota`; for injective `iota` this is an exact
correspondence.

## Main definitions

* `restrictConfig`: pull a configuration on `E` back to `I` along `iota`.
* `reindex`: relabel the queries of a decision tree along `iota`.

## Main results

* `queried_reindex`: the queried set of a reindexed tree is the image of the queried set.
* `mem_queried_reindex_iff`: for injective `iota`, membership in the queried set is exact.
-/


namespace StatMech
namespace OSSS

open DecisionTree

variable {I E : Type*}

/-- Pull a configuration on `E` back to `I` along `iota`:
`(restrictConfig iota ω) i = ω (iota i)`. -/
def restrictConfig (iota : I -> E) (omega : ConfigSpace E) : ConfigSpace I :=
  fun i => omega (iota i)

namespace DecisionTree

/-- Relabel the queries of a decision tree along `iota : I → E`. -/
def reindex (iota : I -> E) : DecisionTree I -> DecisionTree E
  | .leaf b => .leaf b
  | .node i t f => .node (iota i) (reindex iota t) (reindex iota f)

@[simp] theorem eval_reindex (iota : I -> E) (T : DecisionTree I)
    (omega : ConfigSpace E) :
    (T.reindex iota).eval omega = T.eval (restrictConfig iota omega) := by
  induction T with
  | leaf b => rfl
  | node i t f iht ihf =>
      simp only [reindex, eval, restrictConfig]
      split <;> simp_all

@[simp] theorem evalR_reindex (iota : I -> E) (T : DecisionTree I)
    (omega : ConfigSpace E) :
    (T.reindex iota).evalR omega = T.evalR (restrictConfig iota omega) := by
  simp only [evalR, eval_reindex]

variable [DecidableEq I] [DecidableEq E]

theorem queried_reindex (iota : I -> E) (T : DecisionTree I)
    (omega : ConfigSpace E) :
    (T.reindex iota).queried omega =
      (T.queried (restrictConfig iota omega)).image iota := by
  induction T with
  | leaf b => simp [reindex, queried]
  | node i t f iht ihf =>
      simp only [reindex, queried, restrictConfig]
      by_cases h : omega (iota i)
      · simp [h, iht]
      · simp [h, ihf]

theorem mem_queried_reindex_iff (iota : I -> E) (hiota : Function.Injective iota)
    (T : DecisionTree I) (omega : ConfigSpace E) (i : I) :
    iota i ∈ (T.reindex iota).queried omega ↔
      i ∈ T.queried (restrictConfig iota omega) := by
  rw [queried_reindex]
  simp [hiota.eq_iff]

omit [DecidableEq I] in
theorem not_mem_queried_reindex_of_not_range (iota : I -> E)
    (T : DecisionTree I) (omega : ConfigSpace E) (e : E)
    (he : e ∉ Set.range iota) :
    e ∉ (T.reindex iota).queried omega := by
  classical
  rw [queried_reindex]
  intro h
  rw [Finset.mem_image] at h
  obtain ⟨i, _, rfl⟩ := h
  exact he ⟨i, rfl⟩

end DecisionTree
end OSSS
end StatMech
