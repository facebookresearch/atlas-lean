/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.WorkList
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis.WorkList

open scoped NNReal

/-- Nonnegative operation charges for the simple work-list algorithm: `bottomInit i`
charges setting node `i` to bottom, `emptyTest` charges a work-list emptiness test,
and `add i` and `remove i` charge adding and removing node `i`. `constraint i x`
charges evaluation, comparison and assignment together at node `i` and valuation `x`;
`enumerate i` charges dependency retrieval and enumeration together.
This structure imposes no uniform bound over nodes or valuations; numerical upper bounds
are hypotheses of `running_time`. Dependency-set construction is excluded. -/
structure OperationCosts (ι L : Type*) where
  bottomInit : ι → ℝ≥0
  emptyTest : ℝ≥0
  add : ι → ℝ≥0
  remove : ι → ℝ≥0
  constraint : ι → (ι → L) → ℝ≥0
  enumerate : ι → ℝ≥0

/-- The successor of state `(x, W)` for a specified node `i`. If `f x i = x i`,
leave `x` unchanged and erase `i` from `W`. Otherwise update `x i` to `f x i`
and union `dep i` into `W.erase i`. Membership of `i` in `W` is not required
by this definition; it is required for an algorithm step. -/
noncomputable def nextState {ι L : Type*} [DecidableEq ι] [Preorder L]
    (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι)
    (s : (ι → L) × Finset ι) (i : ι) : (ι → L) × Finset ι := by
  classical
  exact if f s.1 i = s.1 i then (s.1, s.2.erase i)
    else (Function.update s.1 i (f s.1 i), s.2.erase i ∪ dep i)

/-- Every permissible node choice gives a transition of the existing algorithm. -/
theorem nextState_step {ι L : Type*} [DecidableEq ι] [Preorder L]
    (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι)
    (s : (ι → L) × Finset ι) (i : ι) (hi : i ∈ s.2) :
    Step f dep s (nextState f dep s i) := by
  classical
  rcases s with ⟨x, W⟩
  by_cases h : f x i = x i
  · simpa [nextState, h] using Step.keep (f := f) (dep := dep) hi h
  · simpa [nextState, h] using Step.update (f := f) (dep := dep) hi h

/-- The charge for processing node `i` in state `(x, W)`. Both branches charge
the emptiness test, removal of `i` and `constraint i x`. If `f x i = x i`,
the successor keeps `x` and erases `i`, with no further charge. Otherwise it updates
`x i` to `f x i` and unions `dep i` into `W.erase i`, also charging `enumerate i`
and one `add j` for each `j ∈ dep i`, even if `j` is already queued.
This definition does not require `i ∈ W`. -/
noncomputable def iterationCost {ι L : Type*} [DecidableEq ι] [Preorder L]
    (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι) (cost : OperationCosts ι L)
    (s : (ι → L) × Finset ι) (i : ι) : ℝ≥0 := by
  classical
  exact cost.emptyTest + cost.remove i + cost.constraint i s.1 +
    if f s.1 i = s.1 i then 0 else cost.enumerate i + ∑ j ∈ dep i, cost.add j

/-- A finite execution of `Step`, retaining node choices and their operation charges.
The reflexive case charges the next emptiness test, so completed runs include the final test;
prefixes ending with a nonempty work-list are allowed and reserve their next test as well.
Initialization is not included. -/
inductive CostedRun {ι L : Type*} [DecidableEq ι] [Preorder L]
    (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι) (cost : OperationCosts ι L) :
    ((ι → L) × Finset ι) → ((ι → L) × Finset ι) → ℝ≥0 → Prop
  | refl (s : (ι → L) × Finset ι) : CostedRun f dep cost s s cost.emptyTest
  | cons {s t : (ι → L) × Finset ι} {time : ℝ≥0} (i : ι) (hi : i ∈ s.2)
      (step : Step f dep s (nextState f dep s i))
      (rest : CostedRun f dep cost (nextState f dep s i) t time) :
      CostedRun f dep cost s t (iterationCost f dep cost s i + time)

/-- Forgetting charges and node choices leaves an execution of `Step`. -/
theorem CostedRun.reduces {ι L : Type*} [DecidableEq ι] [Preorder L]
    {f : (ι → L) →o (ι → L)} {dep : ι → Finset ι} {cost : OperationCosts ι L}
    {s t : (ι → L) × Finset ι} {time : ℝ≥0} (run : CostedRun f dep cost s t time) :
    Relation.ReflTransGen (Step f dep) s t := by
  induction run with
  | refl => exact .refl
  | cons _ _ step _ ih => exact ih.head step

end Cslib.StaticAnalysis.WorkList
