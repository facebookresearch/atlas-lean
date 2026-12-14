/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplexTargetUnop
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientPhase
public import MathlibExt.Algebra.Homology.Functor

/-!
# Naturality of horizontal homology under exact target transformations

The canonical horizontal homology complex comparisons commute with arbitrary
natural transformations between exact additive target functors. Their inverses
retain coefficient maps and original row readouts. Applying homology gives the
same square with the canonical target homology comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCoefficient

attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_op

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  {H J : D ⥤ E} [H.Additive] [J.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]

local notation "U" q => (K.flip.verticalHomologyComplexOfShapes q).unop

/-- Exact target transformations commute with the original horizontal homology
complex comparison. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_naturality_target (τ : H ⟶ J) (q : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app (U q) ≫
        (mapUnopHorizontalHomologyIso K J q).hom =
      (mapUnopHorizontalHomologyIso K H q).hom ≫ horizontalHomologyMap K τ q := by
  apply HomologicalComplex.hom_ext
  intro p
  have h := HomologicalComplex.mapHomologyFunctorIso_naturality_transformation
    (K.flip.X p) q J.op H.op (NatTrans.op τ)
  change homologyMap (((NatTrans.op τ).mapHomologicalComplex (.down ℤ)).app (K.flip.X p)) q ≫
      (((K.flip.X p).sc q).mapHomologyIso H.op).hom =
    (((K.flip.X p).sc q).mapHomologyIso J.op).hom ≫
      (NatTrans.op τ).app ((K.flip.X p).homology q) at h
  change τ.app (Opposite.unop ((K.flip.X p).homology q)) ≫
      (((K.flip.X p).sc q).mapHomologyIso J.op).hom.unop =
    (((K.flip.X p).sc q).mapHomologyIso H.op).hom.unop ≫
      (homologyMap (((NatTrans.op τ).mapHomologicalComplex (.down ℤ)).app (K.flip.X p)) q).unop
  simpa only [CategoryTheory.unop_comp] using (congrArg Quiver.Hom.unop h).symm

/-- The inverse complex comparison retains the actual coefficient map. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_inv_naturality_target (τ : H ⟶ J) (q : ℤ) :
    horizontalHomologyMap K τ q ≫ (mapUnopHorizontalHomologyIso K J q).inv =
      (mapUnopHorizontalHomologyIso K H q).inv ≫
        (τ.mapHomologicalComplex (.up ℤ)).app (U q) := by
  apply (cancel_epi (mapUnopHorizontalHomologyIso K H q).hom).1
  simp only [Category.assoc]
  rw [← mapUnopHorizontalHomologyIso_naturality_target_assoc K τ q,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Each original resolution coordinate satisfies the inverse target naturality square. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_inv_f_naturality_target
    (τ : H ⟶ J) (q p : ℤ) :
    (horizontalHomologyMap K τ q).f p ≫ (mapUnopHorizontalHomologyIso K J q).inv.f p =
      (mapUnopHorizontalHomologyIso K H q).inv.f p ≫ τ.app ((U q).X p) := by
  simpa only [HomologicalComplex.comp_f] using
    congrArg (fun f => f.f p) (mapUnopHorizontalHomologyIso_inv_naturality_target K τ q)

/-- A row readout commutes with every target transformation through the
canonical inverse comparison. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_readout_naturality_target
    (τ : H ⟶ J) (q p : ℤ) {A : D} (v : (U q).X p ⟶ A) :
    (horizontalHomologyMap K τ q).f p ≫ (mapUnopHorizontalHomologyIso K J q).inv.f p ≫
        J.map v =
      (mapUnopHorizontalHomologyIso K H q).inv.f p ≫ H.map v ≫ τ.app A := by
  rw [mapUnopHorizontalHomologyIso_inv_f_naturality_target_assoc K τ q p,
    ← τ.naturality v]

/-- Homology of the same coefficient maps retains the inverse exact target comparison. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_homology_inv_naturality_target
    (τ : H ⟶ J) (q p : ℤ) :
    homologyMap (horizontalHomologyMap K τ q) p ≫
        homologyMap (mapUnopHorizontalHomologyIso K J q).inv p ≫
          (((U q).sc p).mapHomologyIso J).hom =
      homologyMap (mapUnopHorizontalHomologyIso K H q).inv p ≫
        (((U q).sc p).mapHomologyIso H).hom ≫ τ.app ((U q).homology p) := by
  have h := HomologicalComplex.mapHomologyIso_composed_naturality
    (U q) p H J τ (mapUnopHorizontalHomologyIso K H q).symm
      (mapUnopHorizontalHomologyIso K J q).symm (horizontalHomologyMap K τ q)
      (Iso.refl ((U q).homology p))
      (mapUnopHorizontalHomologyIso_inv_naturality_target K τ q)
  change homologyMap (horizontalHomologyMap K τ q) p ≫
      (homologyMap (mapUnopHorizontalHomologyIso K J q).inv p ≫
        (((U q).sc p).mapHomologyIso J).hom ≫ J.map (𝟙 ((U q).homology p))) =
    (homologyMap (mapUnopHorizontalHomologyIso K H q).inv p ≫
      (((U q).sc p).mapHomologyIso H).hom ≫ H.map (𝟙 ((U q).homology p))) ≫
        τ.app ((U q).homology p) at h
  simpa only [Functor.map_id, Category.comp_id, Category.assoc] using h

end HomologicalComplex₂
