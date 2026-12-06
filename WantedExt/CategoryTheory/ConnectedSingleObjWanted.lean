/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.SingleObj

public section

open CategoryTheory

namespace WantedExt.CategoryTheory.ConnectedSingleObj

universe u v

/-- For any object `g` of a connected groupoid `G` (nonempty and connected by finite
zigzags), the canonical functor from `SingleObj (End g)` to `G` is an equivalence.
It sends the unique object to `g` and each arrow to its underlying endomorphism.
The group `End g` has product `f * h = f ∘ h` and unit `𝟙 g`; composition of `x`
followed by `y` in its one-object category is `y * x`.

Source: Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf),
second-edition author manuscript (November 19, 2026 snapshot), Proposition 1.5.13
and its proof, using Theorem 1.5.9 and Example 1.1.4(ii). -/
theorem_wanted singleObj_end_functor_isEquivalence
    {G : Type u} [Groupoid.{v} G] [IsConnected G] (g : G) :
    (SingleObj.functor (MonoidHom.id (End g))).IsEquivalence

end WantedExt.CategoryTheory.ConnectedSingleObj
