/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted

/-- **Function families with no common zero.** A family `F : Set (X → ℂ)` vanishes at no
point if, for every `x : X`, there exists `f ∈ F` such that `f x ≠ 0`. The predicate
`VanishesAtNoPoint` is defined by exactly this condition.

Source: Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*,
v6.3, §11.7, Definition 11.7.7(ii), p. 184, https://www.jirka.org/ra/. -/
def_wanted VanishesAtNoPoint (X : Type*) :
    {P : Set (X → ℂ) → Prop //
      ∀ F : Set (X → ℂ), P F ↔ ∀ x : X, ∃ f ∈ F, f x ≠ 0}

end WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted
