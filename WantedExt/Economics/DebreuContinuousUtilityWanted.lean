/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Debreu's continuous utility representation theorem

A complete, transitive, continuous preference on a second-countable space, or on a connected
separable space, has a continuous real-valued utility representation.

## References

* G. Debreu, Representation of a preference ordering by a numerical function (1954),
  https://doi.org/10.1017/ccol052123736x.007
* G. Debreu, Continuity properties of Paretian utility, International Economic Review 5
  (1964), https://doi.org/10.2307/2525513
-/

@[expose] public section

namespace WantedExt.Economics.DebreuContinuousUtilityWanted

/-- A relation `R` on `X` (`R x y`: `x` is weakly preferred to `y`) is a *rational preference*
if it is complete (`R x y ∨ R y x`) and transitive.
See https://doi.org/10.1017/ccol052123736x.007. -/
def IsRationalPreference {X : Type*} (R : X → X → Prop) : Prop :=
  (∀ x y : X, R x y ∨ R y x) ∧ ∀ x y z : X, R x y → R y z → R x z

/-- A relation `R` on a topological space is *continuous* if for every `x` the upper contour
set `{y | R y x}` and the lower contour set `{y | R x y}` are closed.
See https://doi.org/10.1017/ccol052123736x.007. -/
def IsContinuousPreference {X : Type*} [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  ∀ x : X, IsClosed {y : X | R y x} ∧ IsClosed {y : X | R x y}

/-- A function `u : X → ℝ` *represents* `R` if `R x y ↔ u y ≤ u x` for all `x y`.
See https://doi.org/10.1017/ccol052123736x.007. -/
def Represents {X : Type*} (R : X → X → Prop) (u : X → ℝ) : Prop :=
  ∀ x y : X, R x y ↔ u y ≤ u x

open TopologicalSpace in
/-- **Debreu's continuous utility representation theorem** (Debreu 1954; the open-gap lemma
used in the second-countable case was completed in Debreu 1964). A complete, transitive,
continuous relation on a topological space that is second countable, or connected and
separable, is represented by a continuous `u : X → ℝ`.
See https://doi.org/10.1017/ccol052123736x.007 and https://doi.org/10.2307/2525513. -/
theorem_wanted debreu_continuous_utility_representation {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) :
    IsRationalPreference R → IsContinuousPreference R →
      (SecondCountableTopology X ∨ (ConnectedSpace X ∧ SeparableSpace X)) →
      ∃ u : X → ℝ, Continuous u ∧ Represents R u

end WantedExt.Economics.DebreuContinuousUtilityWanted
