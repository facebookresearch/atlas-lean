/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectFreeMonadEquivalence
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Detecting fixed-object enriched isomorphisms

For simplicial enrichments on a fixed object type `O`, a functor is an isomorphism if all its Hom
simplicial-set maps are isomorphisms. The Hom forgetful functor is the algebra forgetful functor for
the free-path monad and therefore reflects isomorphisms.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects
open FixedObjectFree
variable {O : Type u} {C D : FixedObjects O}

/-- For fixed-object simplicial enrichments `C,D` on `O`, if `homMap f x y` is an isomorphism for
every pair `x,y : O`, then `f : C ⟶ D` is an isomorphism. -/
theorem isIso_of_homMap (f : C ⟶ D) (h : ∀ x y : O, IsIso (homMap f x y)) : IsIso f := by
  let _ : (comparison (O := O)).IsEquivalence := comparison_isEquivalence (O := O)
  let _ : IsIso ((pathMonad O).forget.map ((comparison (O := O)).map f)) :=
    (isIso_pi_iff _).mpr (fun p => h p.1 p.2)
  let _ : IsIso ((comparison (O := O)).map f) :=
    isIso_of_reflects_iso ((comparison (O := O)).map f) (pathMonad O).forget
  exact isIso_of_reflects_iso f (comparison (O := O))

end CategoryTheory.SimplicialEnrichment.FixedObjects
