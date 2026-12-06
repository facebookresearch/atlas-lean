/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.StableSpectraInfinitySource
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Level trivial fibrations and the boundary right lifting property

`IsLevelTrivialFibration f` asks, for every level `n` and dimension `m`, that the underlying map
of simplicial sets of `(evaluation n).map f` have the right lifting property with respect to the
boundary inclusion `∂Δ[m] ⟶ Δ[m]`. That underlying map is the image of `f` under evaluation
followed by the forgetful functor `Under.forget` from pointed simplicial sets
(`evaluation_map_right_eq`). In terms of Mathlib's generating cofibrations
`SSet.modelCategoryQuillen.I` (the boundary inclusions):

* `IsLevelTrivialFibration f` holds exactly when every level map lies in `I.rlp`
  (`isLevelTrivialFibration_iff_rlp_I`);
* equivalently, every level map has the right lifting property with respect to all
  monomorphisms (`isLevelTrivialFibration_iff_rlp_monomorphisms`, by `SSet.rlp_monomorphisms`);
* then every level map lies in `J.rlp`, the class of Kan fibrations
  (`IsLevelTrivialFibration.level_rlp_J`).

Mathlib does not define weak equivalences of simplicial sets, so no comparison with fibrations
that are weak equivalences is made.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.AlgebraicTopology.StableSpectraInfinitySource

open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty MathlibExt.SpectraSource
open SSet.modelCategoryQuillen

variable {E F : SymmetricSpectrum} (f : E ⟶ F)

/-- The level map in `IsLevelTrivialFibration` is the image of `f` under evaluation followed by
the forgetful functor from pointed simplicial sets. -/
theorem evaluation_map_right_eq (n : ℕ) :
    ((SymmetricSpectrum.evaluation n).map f).right =
      (SymmetricSpectrum.evaluation n ⋙ Under.forget _).map f :=
  rfl

/-- `IsLevelTrivialFibration f` is the levelwise right lifting property with respect to the
boundary inclusions `SSet.modelCategoryQuillen.I`. -/
theorem isLevelTrivialFibration_iff_rlp_I :
    IsLevelTrivialFibration f ↔ ∀ n : ℕ, I.rlp ((SymmetricSpectrum.evaluation n).map f).right := by
  constructor
  · rintro hf n _ _ _ ⟨m⟩
    exact hf n m
  · intro hf n m
    exact hf n _ (boundary_ι_mem_I m)

/-- `IsLevelTrivialFibration f` is the levelwise right lifting property with respect to all
monomorphisms of simplicial sets. -/
theorem isLevelTrivialFibration_iff_rlp_monomorphisms :
    IsLevelTrivialFibration f ↔
      ∀ n : ℕ, (monomorphisms SSet).rlp ((SymmetricSpectrum.evaluation n).map f).right := by
  rw [isLevelTrivialFibration_iff_rlp_I, SSet.rlp_monomorphisms]

/-- Every level map of a level trivial fibration is a Kan fibration: it has the right lifting
property with respect to the horn inclusions `SSet.modelCategoryQuillen.J`. -/
theorem IsLevelTrivialFibration.level_rlp_J {f : E ⟶ F} (hf : IsLevelTrivialFibration f)
    (n : ℕ) : J.rlp ((SymmetricSpectrum.evaluation n).map f).right :=
  antitone_rlp J_le_monomorphisms _ ((isLevelTrivialFibration_iff_rlp_monomorphisms f).1 hf n)

end MathlibExt.AlgebraicTopology.StableSpectraInfinitySource
