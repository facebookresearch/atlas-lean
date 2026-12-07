/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimOneMaps
public import MathlibExt.Algebra.Homology.SequentialHolimRightDerived

/-!
# Native degree-zero tower holim maps and the actual first derived limit

The original H¹ comparison of a degree-zero tower holim is natural for its
actual native tower maps. The original product-to-H¹ quotient proves that its
actual native coefficient homology map agrees with the constructed coefficient
comparison on the first right-derived inverse limit.

This earns a natural isomorphism from native holim H¹ to the actual derived
limit functor, with the original chosen comparison as its components. It also
earns coefficient-transformation, identity and composition laws for the actual
native coefficient H¹ maps. Product preservation is used only for their
isomorphism conclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialNativeDerivedHolim

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)] [HasCountableProducts (CochainComplex C ℤ)]

/-- The original actual holim-to-derived comparison. -/
abbrev iso (A : ℕᵒᵖ ⥤ C) := SequentialHolimRightDerived.homologyOneIso A

/-- The original derived-limit quotient is precisely the native product-to-H¹
quotient followed by the original chosen comparison. -/
@[reassoc]
theorem π_iso (A : ℕᵒᵖ ⥤ C) :
    NativeSequentialHolimOne.π A ≫ (iso A).hom = sequentialRightDerivedOneπ A := by
  change NativeSequentialHolimOne.π A ≫
    (degreeZeroTowerHolimHomologyOneIso A).hom ≫ (sequentialLimOneIsoRightDerived A).inv = _
  rw [NativeSequentialHolimOne.π_concreteIso_assoc]; rfl

/-- The original chosen H¹/R¹lim isomorphism is natural for the actual native
holim map of the original strict tower map. -/
@[reassoc]
theorem iso_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    homologyMap (NativeSequentialHolimOne.map a) 1 ≫ (iso B).hom =
      (iso A).hom ≫ SequentialCoefficient.derivedOne.map a := by
  apply (cancel_epi (NativeSequentialHolimOne.π A)).1
  rw [NativeSequentialHolimOne.π_map_assoc, π_iso, π_iso_assoc]
  exact sequentialRightDerivedOneπ_naturality a

/-- The inverse comparison retains the same actual native naturality square. -/
@[reassoc]
theorem iso_inv_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    SequentialCoefficient.derivedOne.map a ≫ (iso B).inv =
      (iso A).inv ≫ homologyMap (NativeSequentialHolimOne.map a) 1 := by
  apply (cancel_mono (iso B).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    iso_naturality, Iso.inv_hom_id_assoc]

/-- This functor uses actual native holim maps and actual native homology maps. -/
def functor : (ℕᵒᵖ ⥤ C) ⥤ C :=
  (whiskeringRight ℕᵒᵖ C (CochainComplex C ℤ)).obj
      (single C (ComplexShape.up ℤ) 0) ⋙
    sequentialHomotopyLimitFunctor (C := C) ⋙ homologyFunctor C (ComplexShape.up ℤ) 1

@[simp]
theorem functor_map {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (functor (C := C)).map a = homologyMap (NativeSequentialHolimOne.map a) 1 := rfl

/-- Its natural isomorphism with the actual first-derived inverse limit has
the original chosen H¹ comparison as every component. -/
def natIso : functor (C := C) ≅ SequentialCoefficient.derivedOne :=
  NatIso.ofComponents iso (fun a => iso_naturality a)

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)] [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The actual native coefficient H¹ map agrees with the previously constructed
actual first-derived coefficient comparison under the original chosen isomorphisms. -/
@[reassoc]
theorem coefficientMap_agreement (A : ℕᵒᵖ ⥤ C) :
    NativeSequentialHolimOne.coefficientHomologyMap F A ≫ (iso (A ⋙ F)).hom =
      F.map (iso A).hom ≫ SequentialCoefficient.comparison F A := by
  apply (cancel_epi (F.map (NativeSequentialHolimOne.π A))).1
  calc
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) := by
      rw [NativeSequentialHolimOne.map_π_coefficientHomologyMap_assoc, π_iso]
    _ = F.map (sequentialRightDerivedOneπ A) ≫ SequentialCoefficient.comparison F A :=
      (SequentialCoefficient.comparison_projection F A).symm
    _ = _ := by rw [← π_iso, F.map_comp, Category.assoc]

/-- The coefficient comparison of the native H¹ functors uses the actual
native coefficient chain map, with its proven naturality. -/
def coefficientNatTrans : functor (C := C) ⋙ F ⟶
    SequentialCoefficient.towerFunctor F ⋙ functor (C := D) where
  app := NativeSequentialHolimOne.coefficientHomologyMap F
  naturality := NativeSequentialHolimOne.coefficientHomologyMap_naturality F

/-- The entire coefficient square is an equality of the actual functor components. -/
@[reassoc]
theorem coefficientNatTrans_agreement (A : ℕᵒᵖ ⥤ C) :
    (coefficientNatTrans F).app A ≫ (natIso (C := D)).hom.app (A ⋙ F) =
      F.map ((natIso (C := C)).hom.app A) ≫ SequentialCoefficient.comparison F A :=
  coefficientMap_agreement F A

/-- The actual native coefficient H¹ map factors through the original chosen
isomorphisms and the actual first-derived coefficient comparison. -/
@[reassoc]
theorem coefficientMap_factorization (A : ℕᵒᵖ ⥤ C) :
    NativeSequentialHolimOne.coefficientHomologyMap F A =
      F.map (iso A).hom ≫ SequentialCoefficient.comparison F A ≫ (iso (A ⋙ F)).inv := by
  apply (cancel_mono (iso (A ⋙ F)).hom).1
  rw [coefficientMap_agreement]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Product preservation makes all three earned factors of the actual native
coefficient H¹ map invertible. -/
instance coefficientMap_isIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    IsIso (NativeSequentialHolimOne.coefficientHomologyMap F A) := by
  rw [coefficientMap_factorization]
  infer_instance

/-- The native coefficient H¹ map commutes with the original short-exact
connecting map itself, rather than only with its derived-limit reading. -/
@[reassoc]
theorem connecting_coefficient_naturality (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    F.map (SequentialHolimRightDerived.connecting S hS) ≫
        NativeSequentialHolimOne.coefficientHomologyMap F S.X₁ =
      SequentialConnectingCoefficients.limitMap F S.X₃ ≫
        SequentialHolimRightDerived.connecting (SequentialConnectingCoefficients.mappedSystem F S)
          (SequentialConnectingCoefficients.mappedSystem_shortExact F S hS) := by
  apply (cancel_mono (iso (S.X₁ ⋙ F)).hom).1
  rw [Category.assoc, coefficientMap_agreement, ← Category.assoc, ← F.map_comp]
  simpa only [Category.assoc] using SequentialHolimRightDerived.connecting_coefficient_read F S hS

/-- A natural transformation of coefficient functors commutes with the actual
native holim H¹ coefficient maps and the actual mapped-tower holim map. -/
@[reassoc]
theorem coefficient_transformation (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    τ.app ((NativeSequentialHolimOne.object A).homology 1) ≫
        NativeSequentialHolimOne.coefficientHomologyMap G A =
      NativeSequentialHolimOne.coefficientHomologyMap F A ≫
        homologyMap (NativeSequentialHolimOne.map (SequentialCoefficient.coefficientTowerMap A τ)) 1 := by
  apply (cancel_mono (iso (A ⋙ G)).hom).1
  calc
    _ = F.map (iso A).hom ≫ τ.app (SequentialCoefficient.derivedOne.obj A) ≫
        SequentialCoefficient.comparison G A := by
      rw [Category.assoc, coefficientMap_agreement, ← Category.assoc, ← τ.naturality,
        Category.assoc]
    _ = F.map (iso A).hom ≫ SequentialCoefficient.comparison F A ≫
        SequentialCoefficient.derivedOne.map (SequentialCoefficient.coefficientTowerMap A τ) := by
      rw [SequentialCoefficient.comparison_coefficient_naturality]
    _ = NativeSequentialHolimOne.coefficientHomologyMap F A ≫ (iso (A ⋙ F)).hom ≫
        SequentialCoefficient.derivedOne.map (SequentialCoefficient.coefficientTowerMap A τ) := by
      rw [coefficientMap_agreement_assoc]
    _ = _ := by rw [Category.assoc, iso_naturality]

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  [HasCountableProducts E] [CountableAB4Star E] [HasLimitsOfShape ℕᵒᵖ E]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ E)] [HasCountableProducts (CochainComplex E ℤ)]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The actual native H¹ coefficient maps compose in the same order as the
coefficient functors. This follows from their proved map agreement, not from
assuming coherence of selected cohomology models. -/
@[reassoc]
theorem coefficient_composition (A : ℕᵒᵖ ⥤ C) :
    NativeSequentialHolimOne.coefficientHomologyMap (F ⋙ G) A =
      G.map (NativeSequentialHolimOne.coefficientHomologyMap F A) ≫
        NativeSequentialHolimOne.coefficientHomologyMap G (A ⋙ F) := by
  apply (cancel_mono (iso ((A ⋙ F) ⋙ G)).hom).1
  calc
    _ = G.map (F.map (iso A).hom) ≫ SequentialCoefficient.comparison (F ⋙ G) A := by
      rw [coefficientMap_agreement]; rfl
    _ = G.map (F.map (iso A).hom) ≫ G.map (SequentialCoefficient.comparison F A) ≫
        SequentialCoefficient.comparison G (A ⋙ F) := by
      rw [SequentialCoefficient.comparison_composition, Category.assoc]
    _ = G.map (F.map (iso A).hom ≫ SequentialCoefficient.comparison F A) ≫
        SequentialCoefficient.comparison G (A ⋙ F) := by rw [G.map_comp, Category.assoc]
    _ = G.map (NativeSequentialHolimOne.coefficientHomologyMap F A ≫ (iso (A ⋙ F)).hom) ≫
        SequentialCoefficient.comparison G (A ⋙ F) := by rw [coefficientMap_agreement]
    _ = G.map (NativeSequentialHolimOne.coefficientHomologyMap F A) ≫
        G.map (iso (A ⋙ F)).hom ≫ SequentialCoefficient.comparison G (A ⋙ F) := by
      rw [G.map_comp, Category.assoc]
    _ = _ := by rw [Category.assoc, coefficientMap_agreement]

end Composition

end Coefficients

/-- The original connecting maps are natural for the actual native holim
map induced by the kernel component of a short-exact system map. -/
@[reassoc]
theorem connecting_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (a : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    SequentialHolimRightDerived.connecting S hS ≫
        homologyMap (NativeSequentialHolimOne.map a.τ₁) 1 =
      limMap a.τ₃ ≫ SequentialHolimRightDerived.connecting T hT := by
  apply (cancel_mono (iso T.X₁).hom).1
  rw [Category.assoc, iso_naturality]
  simpa only [Category.assoc] using SequentialHolimRightDerived.connecting_read_naturality a hS hT

/-- The actual native middle-tower holim map kills every original connecting
class, not merely its image in an abstract derived-limit presentation. -/
theorem connecting_middle_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    SequentialHolimRightDerived.connecting S hS ≫
      homologyMap (NativeSequentialHolimOne.map S.f) 1 = 0 := by
  apply (cancel_mono (iso S.X₂).hom).1
  rw [Category.assoc, iso_naturality, CategoryTheory.Limits.zero_comp]
  exact SequentialHolimRightDerived.connecting_read_middle_zero S hS

/-- Identity coefficients give the identity on actual native holim H¹. -/
@[simp]
theorem coefficientMap_identity (A : ℕᵒᵖ ⥤ C) :
    NativeSequentialHolimOne.coefficientHomologyMap (𝟭 C) A = 𝟙 _ := by
  apply (cancel_mono (iso A).hom).1
  rw [coefficientMap_agreement, SequentialCoefficient.comparison_identity,
    Category.comp_id, Category.id_comp]; rfl

end CochainComplex.SequentialNativeDerivedHolim
