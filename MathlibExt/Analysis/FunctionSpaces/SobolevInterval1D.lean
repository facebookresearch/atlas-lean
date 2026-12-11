/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# One-dimensional `W^{1,2}` notions: definitions

These are the definitions that the `theorem_wanted` statement
`exists_freeBoundary_limit` of
`WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted` uses,
moved here from that module so that its proof can import them from
`MathlibExt`: the weak derivative on an interval and membership in
`W^{1,2}(0, L)`, built directly on the standard test-function
characterization since Mathlib has no Sobolev spaces.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- Weak derivative on `(0, L)`: `g` is the weak derivative of `u` when
`∫ u φ' = -∫ g φ` for every smooth compactly supported test function `φ`
supported in `(0, L)`. Mathlib has no Sobolev spaces, so the `W^{1,2}(0, L)`
notions below are built directly on this standard characterization. -/
def IsWeakDeriv1D (L : ℝ) (u g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo (0 : ℝ) L →
    ∫ x in Set.Ioo (0 : ℝ) L, u x * deriv φ x =
      -∫ x in Set.Ioo (0 : ℝ) L, g x * φ x

/-- Membership in the Sobolev space `W^{1,2}(0, L)`: `u ∈ L²` and `u` has a
weak derivative in `L²` in the sense of `IsWeakDeriv1D`. -/
def MemW12 (L : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ∧
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ∧
      IsWeakDeriv1D L u g

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
