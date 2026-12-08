/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnor
public import MathlibExt.Algebra.Homology.SequentialCompletionCoefficients
public import MathlibExt.Algebra.Homology.HomologySequenceMap
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Actual coefficient maps of the Milnor product-difference model

An exact additive functor preserving countable products and sequential
limits maps the original limit-product-difference sequence to its mapped
tower sequence. The native homology comparison and exact-functor boundary
naturality preserve its actual connecting map. Both category universes
remain independent. No Milnor sequence or connecting morphism is supplied
as an unconstrained output.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex.SequentialMilnorCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

private instance cochain_preserves_products : PreservesLimitsOfShape (Discrete ℕ) F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.eval C (.up ℤ) n ⋙ Φ)
    infer_instance)

private instance cochain_preserves_limits : PreservesLimitsOfShape ℕᵒᵖ F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape ℕᵒᵖ (HomologicalComplex.eval C (.up ℤ) n ⋙ Φ)
    infer_instance)

private instance cochain_preserves_finite_limits : PreservesFiniteLimits F where
  preservesFiniteLimits J _ _ :=
    HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
      change PreservesLimitsOfShape J (HomologicalComplex.eval C (.up ℤ) n ⋙ Φ)
      infer_instance)

private instance cochain_preserves_finite_colimits : PreservesFiniteColimits F where
  preservesFiniteColimits J _ _ :=
    HomologicalComplex.preservesColimitsOfShape_of_eval F (fun n => by
      change PreservesColimitsOfShape J (HomologicalComplex.eval C (.up ℤ) n ⋙ Φ)
      infer_instance)

variable (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The actual homology tower comparison is the native exact-functor
homology comparison in every original tower object. -/
def homologyTowerIso (n : ℤ) :
    sequentialHomologyTower A n ⋙ Φ ≅ sequentialHomologyTower (A ⋙ F) n :=
  NatIso.ofComponents
    (fun k => ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj k)).symm)
    (fun k l a => (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
      (A.map a))

/-- Its forward component is the original inverse homology comparison. -/
@[simp]
theorem homologyTowerIso_hom_app (n : ℤ) (k : ℕᵒᵖ) :
    (homologyTowerIso Φ A n).hom.app k =
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj k)).inv := rfl

/-- The actual mapped product-difference sequence retains the native
limit-post map and canonical countable-product comparison. -/
def sequenceMap : (sequentialLimitShortComplex A).map F ⟶
    sequentialLimitShortComplex (A ⋙ F) where
  τ₁ := limit.post A F
  τ₂ := piComparison F (fun k : ℕ => A.obj (op k))
  τ₃ := piComparison F (fun k : ℕ => A.obj (op k))
  comm₁₂ := CochainComplex.sequentialLimitPost_toProduct Φ A
  comm₂₃ := (sequentialDifference_piComparison F A).symm

/-- Preservation of the actual tower limit and product earns the
isomorphism of the original product-difference sequences. -/
def sequenceIso : (sequentialLimitShortComplex A).map F ≅
    sequentialLimitShortComplex (A ⋙ F) :=
  ShortComplex.isoMk (CochainComplex.sequentialLimitCoefficientIso Φ A)
    (PreservesProduct.iso F (fun k : ℕ => A.obj (op k)))
    (PreservesProduct.iso F (fun k : ℕ => A.obj (op k)))
    (by simpa only [CochainComplex.sequentialLimitCoefficientIso_hom,
      PreservesProduct.iso_hom] using (sequenceMap Φ A).comm₁₂)
    (by simpa only [PreservesProduct.iso_hom] using (sequenceMap Φ A).comm₂₃)

/-- The earned sequence isomorphism has the previously defined actual
coefficient map as its forward map. -/
@[simp]
theorem sequenceIso_hom : (sequenceIso Φ A).hom = sequenceMap Φ A := by
  apply ShortComplex.hom_ext
  · exact CochainComplex.sequentialLimitCoefficientIso_hom Φ A
  · exact PreservesProduct.iso_hom F (fun k : ℕ => A.obj (op k))
  · exact PreservesProduct.iso_hom F (fun k : ℕ => A.obj (op k))

/-- Exact coefficient change preserves the actual difference epimorphism,
using the earned product comparison rather than an input outcome isomorphism. -/
theorem difference_epi (hA : Epi (sequentialDifference A)) :
    Epi (sequentialDifference (A ⋙ F)) := by
  letI : Epi (sequentialDifference A) := hA
  let e := PreservesProduct.iso F (fun k : ℕ => A.obj (op k))
  have he : sequentialDifference (A ⋙ F) = e.inv ≫ F.map (sequentialDifference A) ≫ e.hom := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    simpa only [e, PreservesProduct.iso_hom] using (sequentialDifference_piComparison F A).symm
  rw [he]
  infer_instance

/-- The middle homology coefficient map retains the native limit-post map. -/
def limitHomologyMap (n : ℤ) :
    Φ.obj ((limit A).homology n) ⟶ (limit (A ⋙ F)).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (limit A)).inv ≫
    homologyMap (limit.post A F) n

/-- The original product homology coefficient map uses the same canonical
product comparison as the mapped sequence. -/
def productHomologyMap (n : ℤ) :
    Φ.obj ((sequentialProduct A).homology n) ⟶ (sequentialProduct (A ⋙ F)).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (sequentialProduct A)).inv ≫
    homologyMap (piComparison F (fun k : ℕ => A.obj (op k))) n

/-- The actual connecting boundary preserves the original coefficient
maps through the canonical exact-functor homology comparisons. -/
@[reassoc]
theorem boundary_square (hA : Epi (sequentialDifference A)) (n : ℤ) :
    productHomologyMap Φ A (n - 1) ≫
        sequentialLimitHomologyBoundary (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega) =
      Φ.map (sequentialLimitHomologyBoundary A hA (n - 1) n (by omega)) ≫
        limitHomologyMap Φ A n :=
  CategoryTheory.ShortComplex.ShortExact.mapHomologyFunctorIso_inv_comp_δ_naturality Φ
    (sequentialLimitShortComplex_shortExact_of_epi A hA)
    (sequentialLimitShortComplex_shortExact_of_epi (A ⋙ F) (difference_epi Φ A hA))
    (sequenceMap Φ A) (n - 1) n (by omega)

/-- The product of the original homology-tower coefficient maps. -/
def homologyProductMap (n : ℤ) :
    Φ.obj (sequentialProduct (sequentialHomologyTower A n)) ⟶
      sequentialProduct (sequentialHomologyTower (A ⋙ F) n) :=
  piComparison Φ (fun k : ℕ => (A.obj (op k)).homology n) ≫
    sequentialProductMap (homologyTowerIso Φ A n).hom

/-- Exact-product homology charts preserve the actual coefficient
product map and every original tower projection. -/
@[reassoc]
theorem product_homology_square (n : ℤ) :
    Φ.map (sequentialProductHomologyIso A n).hom ≫ homologyProductMap Φ A n =
      productHomologyMap Φ A n ≫ (sequentialProductHomologyIso (A ⋙ F) n).hom := by
  apply Pi.hom_ext
  intro k
  have hL :
      (Φ.map (sequentialProductHomologyIso A n).hom ≫ homologyProductMap Φ A n) ≫
          Pi.π (fun k : ℕ => ((A ⋙ F).obj (op k)).homology n) k =
        Φ.map (homologyMap (Pi.π (fun k : ℕ => A.obj (op k)) k) n) ≫
          ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj (op k))).inv := by
    simp only [homologyProductMap, Category.assoc, sequentialProductMap_π,
      homologyTowerIso_hom_app]
    rw [piComparison_π_assoc, ← Category.assoc, ← Φ.map_comp,
      sequentialProductHomologyIso_hom_π]
  have hR :
      (productHomologyMap Φ A n ≫ (sequentialProductHomologyIso (A ⋙ F) n).hom) ≫
          Pi.π (fun k : ℕ => ((A ⋙ F).obj (op k)).homology n) k =
        ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app
          (sequentialProduct A)).inv ≫
          homologyMap (F.map (Pi.π (fun k : ℕ => A.obj (op k)) k)) n := by
    simp only [productHomologyMap, Category.assoc, sequentialProductHomologyIso_hom_π]
    rw [← homologyMap_comp, piComparison_π]
  rw [hL, hR]
  exact (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
    (Pi.π (fun k : ℕ => A.obj (op k)) k)

end HomologicalComplex.SequentialMilnorCoefficients
