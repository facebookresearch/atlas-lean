/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModel
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps
public import MathlibExt.Algebra.Homology.TotalComplexMap
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Coefficients on the actual injective Cartan–Eilenberg product total

The original termwise lower bound and the recorded zero-column and
negative-resolution support give a bounded-below injective total. Its actual
augmentation is a quasi-isomorphism by the existing signed total theorem.

For a coefficient functor preserving the indicated product fibers, the existing
map-total comparison identifies the mapped product total with termwise
coefficients on this same injective total. The comparison retains the original
augmentation and every actual compatible bicomplex map. Product preservation is
an explicit coefficient hypothesis; additivity alone does not supply it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A B : CochainComplex C ℤ}

/-- The actual total terms are injective, by projectivity of the original
opposite-category total terms. -/
theorem injective_productTotalComplex_X
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (n : ℤ) :
    Injective (Q.productTotalComplex.X n) := by
  change Injective (Opposite.unop (Q.totalComplex.X n))
  exact Injective.injective_iff_projective_op.mpr (Q.projective_totalComplex_X n)

/-- An actual termwise bound on the input bounds this chosen CE total.
The cohomological predicate `A.IsGE b` is not used as a substitute. -/
theorem productTotalComplex_isStrictlyGE
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : Q.productTotalComplex.IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  change IsZero (Opposite.unop (Q.totalComplex.X n))
  exact (Q.totalDegree_isZero_of_original_bound b n
    (fun p hp => (hA p hp).op) hn).unop

/-- The bounded-below injective theorem applies to the actual total after
its strict support has been earned from the stored CE fields. -/
theorem productTotalComplex_isKInjective
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : Q.productTotalComplex.IsKInjective := by
  letI : Q.productTotalComplex.IsStrictlyGE b := Q.productTotalComplex_isStrictlyGE b hA
  letI : ∀ n : ℤ, Injective (Q.productTotalComplex.X n) :=
    Q.injective_productTotalComplex_X
  exact CochainComplex.isKInjective_of_injective Q.productTotalComplex b

/-- Dualize the actual integer total map, retaining the original degree labels. -/
def productTotalComplexMap
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) : P.productTotalComplex ⟶ Q.productTotalComplex :=
  (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (HomologicalComplex₂.total.map w (.down ℤ)).op

/-- The product-total map retains the original augmentation square. -/
@[reassoc]
theorem productTotalComplexMap_augmentation
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op) :
    P.productTotalAugmentation ≫ productTotalComplexMap P Q w =
      f ≫ Q.productTotalAugmentation := by
  ext n
  have h := HomologicalComplex.congr_hom
    (Q.totalAugmentation_naturality P
      ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op) w hw) n
  simpa only [HomologicalComplex.comp_f, unop_comp, Quiver.Hom.unop_op] using
    congrArg (fun g => g.unop) h

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]

/-- The existing map-total isomorphism, dualized once, reads the actual product total. -/
def productTotalCoefficientIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    (F.mapHomologicalComplex (.up ℤ)).obj Q.productTotalComplex ≅
      F.rightMappedTotalInt A Q :=
  ((HomologicalComplex.unopFunctor D (.down ℤ)).mapIso
    (HomologicalComplex₂.mapTotalIso F.op (.down ℤ) Q.bicomplex).op).symm

/-- The actual degreewise mapped total map. Its opposite direction is the
direction of the original certified CE lift. -/
def mappedProductTotalComplexMap
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) :
    F.rightMappedTotalInt A P ⟶ F.rightMappedTotalInt B Q :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (HomologicalComplex₂.total.map (F.op.mapBicomplexIntFunctor.map w) (.down ℤ)).op

private theorem mapTotal_inv_augmentation
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    (HomologicalComplex₂.mapTotalIso F.op (.down ℤ) Q.bicomplex).inv ≫
        (F.op.mapHomologicalComplex (.down ℤ)).map Q.totalAugmentation =
      Q.mappedTotalAugmentation F.op := by
  ext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  subst n
  rw [HomologicalComplex.comp_f]
  change _ ≫ ((HomologicalComplex₂.mapTotalXIso F.op (.down ℤ)
    Q.bicomplex (p + q)).inv ≫ F.op.map (Q.totalAugmentation.f (p + q))) = _
  rw [HomologicalComplex₂.mapped_ιTotal_comp_mapTotalXIso_inv_assoc,
    ← F.op.map_comp]
  by_cases hq : q = 0
  · subst q
    simpa only [add_zero] using
      (congrArg F.op.map (Q.ιTotal_totalAugmentation_zero p)).trans
        (Q.ιTotal_mappedTotalAugmentation_zero F.op p).symm
  · rw [Q.ιTotal_totalAugmentation_ne_zero p q hq, F.op.map_zero]
    exact ((F.op.mapBicomplexInt Q.bicomplex).
      ι_totalAugmentationComponentDownInt_ne_zero _
        (Q.mappedAugmentation F.op) p q (p + q) rfl hq).symm

/-- The original termwise augmentation followed by the product comparison
is literally the existing mapped CE augmentation. -/
@[reassoc]
theorem productTotalCoefficientIso_augmentation
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    (F.mapHomologicalComplex (.up ℤ)).map Q.productTotalAugmentation ≫
        (productTotalCoefficientIso F Q).hom = Q.mappedProductTotalAugmentation F := by
  ext n
  have h := HomologicalComplex.congr_hom (mapTotal_inv_augmentation F Q) n
  simpa only [HomologicalComplex.comp_f, unop_comp] using
    congrArg (fun g => g.unop) h

/-- Reading the mapped augmentation through the inverse comparison recovers
the same original termwise coefficient map. -/
@[reassoc]
theorem productTotalCoefficientIso_inv_augmentation
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    Q.mappedProductTotalAugmentation F ≫ (productTotalCoefficientIso F Q).inv =
      (F.mapHomologicalComplex (.up ℤ)).map Q.productTotalAugmentation := by
  rw [← productTotalCoefficientIso_augmentation F Q, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The comparison commutes with the actual product-total maps of an arbitrary
bicomplex morphism; no model comparison is an input. -/
@[reassoc]
theorem productTotalCoefficientIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) :
    (F.mapHomologicalComplex (.up ℤ)).map (productTotalComplexMap P Q w) ≫
        (productTotalCoefficientIso F Q).hom =
      (productTotalCoefficientIso F P).hom ≫ mappedProductTotalComplexMap F P Q w := by
  ext n
  have h := HomologicalComplex.congr_hom
    ((HomologicalComplex₂.mapTotalNatIso F.op (.down ℤ)).inv.naturality w) n
  simpa only [HomologicalComplex.comp_f, unop_comp] using
    (congrArg (fun g => g.unop) h).symm

/-- The inverse comparison reads the same actual mapped bicomplex morphism. -/
@[reassoc]
theorem productTotalCoefficientIso_inv_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) :
    mappedProductTotalComplexMap F P Q w ≫ (productTotalCoefficientIso F Q).inv =
      (productTotalCoefficientIso F P).inv ≫
        (F.mapHomologicalComplex (.up ℤ)).map (productTotalComplexMap P Q w) := by
  apply (cancel_epi (productTotalCoefficientIso F P).hom).1
  rw [← Category.assoc, ← productTotalCoefficientIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end Coefficients

end CochainComplex.InjectiveCartanEilenbergResolutionInt
