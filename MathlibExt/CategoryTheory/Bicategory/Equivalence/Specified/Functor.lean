/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified

/-!
# Functor equivalences induced by specified bicategorical equivalences

Pre- and postcomposition by the forward or inverse one-cell of specified
bicategorical equivalence data are equivalences of hom categories. Only the
chosen hom, inverse, unit, and counit isomorphisms are used; no triangle axiom
is required.

The four historical declarations taking an adjoint equivalence are retained
with their existing names and signatures as compatibility delegates.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace SpecifiedEquivalence

/-- Postcomposition by the forward cell of specified equivalence data is an
ordinary equivalence of hom categories. -/
theorem isEquivalence_postcomp {b c : B}
    (e : SpecifiedEquivalence b c) (x : B) :
    (postcomp x e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (postcomp x e.inv)
    ((rightUnitorNatIso x b).symm ≪≫
      (postcomposing x b b).mapIso e.unit ≪≫
      (associatorNatIsoLeft x e.hom e.inv).symm)
    (associatorNatIsoLeft x e.inv e.hom ≪≫
      (postcomposing x c c).mapIso e.counit ≪≫
      rightUnitorNatIso x c)

/-- Postcomposition by the chosen inverse cell of specified equivalence data
is an ordinary equivalence of hom categories. -/
theorem isEquivalence_postcomp_inv {b c : B}
    (e : SpecifiedEquivalence b c) (x : B) :
    (postcomp x e.inv).IsEquivalence :=
  e.symm.isEquivalence_postcomp x

/-- Precomposition by the forward cell of specified equivalence data is an
ordinary equivalence of hom categories. -/
theorem isEquivalence_precomp {a b : B}
    (e : SpecifiedEquivalence a b) (z : B) :
    (precomp z e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (precomp z e.inv)
    ((leftUnitorNatIso b z).symm ≪≫
      (precomposing b b z).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom z)
    ((associatorNatIsoRight e.hom e.inv z).symm ≪≫
      (precomposing a a z).mapIso e.unit.symm ≪≫
      leftUnitorNatIso a z)

/-- Precomposition by the chosen inverse cell of specified equivalence data
is an ordinary equivalence of hom categories. -/
theorem isEquivalence_precomp_inv {a b : B}
    (e : SpecifiedEquivalence a b) (z : B) :
    (precomp z e.inv).IsEquivalence :=
  e.symm.isEquivalence_precomp z

end SpecifiedEquivalence

/-- Compatibility signature: postcomposition by an adjoint equivalence. -/
theorem isEquivalence_postcomp (x : B) {b c : B} (e : b ≌ c) :
    (postcomp x e.hom).IsEquivalence :=
  e.toSpecified.isEquivalence_postcomp x

/-- Compatibility signature: postcomposition by the inverse adjoint-
equivalence cell. -/
theorem isEquivalence_postcomp_inv (x : B) {b c : B} (e : b ≌ c) :
    (postcomp x e.inv).IsEquivalence :=
  e.toSpecified.isEquivalence_postcomp_inv x

/-- Compatibility signature: precomposition by an adjoint equivalence. -/
theorem isEquivalence_precomp {a b : B} (e : a ≌ b) (z : B) :
    (precomp z e.hom).IsEquivalence :=
  e.toSpecified.isEquivalence_precomp z

/-- Compatibility signature: precomposition by the inverse adjoint-
equivalence cell. -/
theorem isEquivalence_precomp_inv {a b : B} (e : a ≌ b) (z : B) :
    (precomp z e.inv).IsEquivalence :=
  e.toSpecified.isEquivalence_precomp_inv z

end Bicategory

end CategoryTheory
