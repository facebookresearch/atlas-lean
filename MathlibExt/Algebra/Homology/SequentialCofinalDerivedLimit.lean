/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialCofinalLimitMaps
public import MathlibExt.Algebra.Homology.AdjointDerivedComposition
public import MathlibExt.Algebra.Homology.AbelianInverseSystemDerivedLimit

/-!
# Unbounded derived limits under cofinal restriction

Let C be an abelian category with enough injectives and exact countable
products, and let u : ℕ → ℕ be monotone and cofinal. Restricting inverse
systems along u preserves their unbounded right derived limits.

The comparison derives the ordinary limit restriction map and identifies
derivation of the composite with restriction followed by Rlim. Restriction
is right adjoint to exact extension along the least-ceiling function and
preserves K-injective complexes; its derived functor agrees with exact
restriction on the derived category.

The resulting natural isomorphism commutes with the universal units.
On a complex of inverse systems, its unit factor is degreewise limit.pre.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialCofinalDerivedLimit

universe uC vC

variable (u : SequentialCofinalIndex) {C : Type uC} [Category.{vC} C] [Abelian C]
  [EnoughInjectives C] [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

abbrev restriction := SequentialCofinalReindexing.restriction u (C := C)
abbrev limC := SequentialCofinalLimitMaps.limC (C := C)
abbrev Rlim := AbelianInverseSystemDerivedLimit.derivedLimit (C := C)

def ordinaryDerivedMap : Rlim (C := C) ⟶
    UnboundedRightDerived.functor (restriction u (C := C) ⋙ limC (C := C)) :=
  UnboundedRightDerivedNatTrans.map (SequentialCofinalLimitMaps.ordinaryIso u).inv

instance ordinaryDerivedMap_isIso : IsIso (ordinaryDerivedMap u (C := C)) := by
  change IsIso (Functor.rightDerivedNatIso
    (UnboundedRightDerived.functor (limC (C := C)))
    (UnboundedRightDerived.functor (restriction u (C := C) ⋙ limC (C := C)))
    (UnboundedRightDerived.unitNat (limC (C := C)))
    (UnboundedRightDerived.unitNat (restriction u (C := C) ⋙ limC (C := C)))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
    (isoWhiskerRight (NatIso.mapHomologicalComplex
      (SequentialCofinalLimitMaps.ordinaryIso u).symm (ComplexShape.up ℤ)) DerivedCategory.Q)).hom
  infer_instance

def compositionIso : UnboundedRightDerived.functor (restriction u (C := C) ⋙ limC (C := C)) ≅
    UnboundedRightDerived.functor (restriction u (C := C)) ⋙ Rlim (C := C) :=
  AdjointDerivedComposition.comparisonIso (SequentialCofinalReindexing.adjunction u) (limC (C := C))

def exactTransport : UnboundedRightDerived.functor (restriction u (C := C)) ⋙ Rlim (C := C) ≅
    (restriction u (C := C)).mapDerivedCategory ⋙ Rlim (C := C) :=
  isoWhiskerRight (UnboundedRightDerivedExact.comparisonIso (restriction u (C := C))) (Rlim (C := C))

/-- The derived-limit comparison under cofinal restriction, obtained by deriving
the ordinary limit map and composing the adjunction and exactness comparisons. -/
def comparison : Rlim (C := C) ⟶ (restriction u (C := C)).mapDerivedCategory ⋙ Rlim (C := C) :=
  ordinaryDerivedMap u ≫ (compositionIso u).hom ≫ (exactTransport u).hom

instance comparison_isIso : IsIso (comparison u (C := C)) := by
  dsimp only [comparison]
  infer_instance

def comparisonIso : Rlim (C := C) ≅ (restriction u (C := C)).mapDerivedCategory ⋙ Rlim (C := C) :=
  asIso (comparison u)

@[reassoc]
theorem unit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    AbelianInverseSystemDerivedLimit.unit I ≫ (comparison u).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map (SequentialCofinalLimitMaps.strictMap u I) ≫
        AbelianInverseSystemDerivedLimit.unit ((SequentialCofinalReindexing.complexes u).obj I) ≫
        (Rlim (C := C)).map ((restriction u (C := C)).mapDerivedCategoryFactors.inv.app I) := by
  have hc := NatTrans.congr_app
    (AdjointDerivedComposition.unit_comparisonNat
      (F := restriction u (C := C)) (limC (C := C))) I
  dsimp only [comparison, NatTrans.comp_app, ordinaryDerivedMap]
  simp only [Category.assoc]
  rw [UnboundedRightDerivedNatTrans.unit_factor_assoc, reassoc_of% hc]
  rw [UnboundedRightDerivedComposition.unitNat_app]
  dsimp only [exactTransport, isoWhiskerRight_hom, Functor.whiskerRight_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp, UnboundedRightDerivedExact.unit_comparison]
  rw [← Functor.map_comp_assoc]
  rfl

def reindexedMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (Rlim (C := C)).obj (DerivedCategory.Q.obj I) ⟶
      (Rlim (C := C)).obj (DerivedCategory.Q.obj ((SequentialCofinalReindexing.complexes u).obj I)) :=
  (comparison u).app (DerivedCategory.Q.obj I) ≫
    (Rlim (C := C)).map ((restriction u (C := C)).mapDerivedCategoryFactors.hom.app I)

instance reindexedMap_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : IsIso (reindexedMap u I) := by
  dsimp only [reindexedMap]
  infer_instance

@[reassoc]
theorem unit_reindexedMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    AbelianInverseSystemDerivedLimit.unit I ≫ reindexedMap u I =
      DerivedCategory.Q.map (SequentialCofinalLimitMaps.strictMap u I) ≫
        AbelianInverseSystemDerivedLimit.unit ((SequentialCofinalReindexing.complexes u).obj I) := by
  rw [reindexedMap, unit_factor_assoc]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    Functor.map_id, Category.comp_id]

@[reassoc]
theorem comparison_naturality {I J : DerivedCategory (ℕᵒᵖ ⥤ C)} (f : I ⟶ J) :
    (Rlim (C := C)).map f ≫ (comparison u).app J =
      (comparison u).app I ≫ (Rlim (C := C)).map ((restriction u (C := C)).mapDerivedCategory.map f) :=
  (comparison u).naturality f

@[reassoc]
theorem reindexedMap_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (f : I ⟶ J) :
    (Rlim (C := C)).map (DerivedCategory.Q.map f) ≫ reindexedMap u J =
      reindexedMap u I ≫ (Rlim (C := C)).map
        (DerivedCategory.Q.map ((SequentialCofinalReindexing.complexes u).map f)) := by
  dsimp only [reindexedMap]
  rw [← Category.assoc, (comparison u).naturality]
  simp only [Category.assoc]
  rw [← Functor.map_comp, (restriction u (C := C)).mapDerivedCategoryFactors_hom_naturality,
    Functor.map_comp]
  simp only [Category.assoc]

end CochainComplex.SequentialCofinalDerivedLimit
