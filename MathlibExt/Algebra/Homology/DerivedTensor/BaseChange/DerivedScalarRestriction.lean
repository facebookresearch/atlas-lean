/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.ScalarExtensionComplex
public import Mathlib.Algebra.Homology.Localization

/-!
# Exact derived scalar restriction with generic carrier worlds

Native restriction of scalars preserves every actual cochain quasi-isomorphism, so it
localizes on the full derived category. Source ring, target ring and coefficient carrier
universes are independent; the common carrier world contains all three. The comparison
uses the actual unbounded cochain representative and its restricted scalar action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [HasDerivedCategory (ModuleCat.{max u v w} R)]
  [HasDerivedCategory (ModuleCat.{max u v w} S)]

/-- Exact scalar restriction on the full derived category, reusing the native exact-functor
localization constructor in the genuine common carrier world. -/
def scalarDerivedRestriction (f : R →+* S) :
    DerivedCategory (ModuleCat.{max u v w} S) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) := by
  letI := restrictModules_preservesHomology.{u, v, w} f
  exact (restrictModules.{u, v, w} f).mapHomologicalComplexUpToQuasiIso (ComplexShape.up ℤ)

instance scalarDerivedRestriction_lifting (f : R →+* S) :
    Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{max u v w} S))
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} S) (ComplexShape.up ℤ))
      (restrictComplexFunctor.{u, v, w} f ⋙ DerivedCategory.Q)
      (scalarDerivedRestriction.{u, v, w} f) := by
  letI := restrictModules_preservesHomology.{u, v, w} f
  dsimp only [scalarDerivedRestriction]
  infer_instance

/-- The native exact-functor comparison computes restriction on each unbounded representative. -/
def scalarDerivedRestrictionComputation (f : R →+* S) :
    DerivedCategory.Q ⋙ scalarDerivedRestriction.{u, v, w} f ≅
      restrictComplexFunctor.{u, v, w} f ⋙ DerivedCategory.Q := by
  letI := restrictModules_preservesHomology.{u, v, w} f
  exact (restrictModules.{u, v, w} f).mapHomologicalComplexUpToQuasiIsoFactors
    (ComplexShape.up ℤ)

/-- The actual coefficient map is computed by its actual restricted cochain map. -/
theorem scalarDerivedRestriction_map (f : R →+* S)
    {L L' : CochainComplex (ModuleCat.{max u v w} S) ℤ} (g : L ⟶ L') :
    (scalarDerivedRestriction.{u, v, w} f).map (DerivedCategory.Q.map g) =
      (scalarDerivedRestrictionComputation f).hom.app L ≫
        DerivedCategory.Q.map ((restrictComplexFunctor.{u, v, w} f).map g) ≫
          (scalarDerivedRestrictionComputation f).inv.app L' := by
  apply (cancel_mono (scalarDerivedRestrictionComputation f).hom.app L').1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (scalarDerivedRestrictionComputation f).hom.naturality g

end ModuleCat.DerivedTensor.BaseChange
