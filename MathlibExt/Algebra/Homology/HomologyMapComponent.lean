/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology maps determined by the middle component

Let C be a category with zero morphisms. Two maps between short complexes
whose homology exists induce the same homology map whenever their middle
components agree. Their left and right components may differ. No abelian or
preadditive structure is needed, and the category object and morphism
universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]

/-- Let C be a category with zero morphisms, and let S,T be
short complexes in C with homology. If two maps f,g : S → T have
the same middle component S₂ → T₂, then H(f) = H(g).
The left and right components may differ. -/
theorem homologyMap_eq_of_middle (f g : S ⟶ T) (h : f.τ₂ = g.τ₂) :
    homologyMap f = homologyMap g := by
  apply (cancel_epi S.homologyπ).mp
  apply (cancel_mono T.homologyι).mp
  simpa only [Category.assoc, π_homologyMap_ι, h]

end CategoryTheory.ShortComplex
