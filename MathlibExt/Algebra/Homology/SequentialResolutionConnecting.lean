/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialDerivedMilnor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnectingCoefficients

/-!
# Connecting maps in homology of actual inverse-resolution limits

The preceding Milnor injection identifies the first derived limit of a tower
with degree-one homology of the limit of its actual injective-resolution tower.
This file reads the original short-exact-system connecting map in those homology
coordinates. Naturality uses the original system morphism and an actual cochain
lift respecting the zero-degree augmentation.

The actual derived-limit coefficient comparison also gives a comparison between
the homology objects of two such resolution limits. Its two coordinate changes
are the earned Milnor realization isomorphisms. The defining equation records
the original coefficient map, and both resolution lifts and composition of
coefficient functors preserve that equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace HomologicalComplex.SequentialResolutionConnecting

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- The actual degree-one homology of the limit of a supplied resolution tower. -/
abbrev homology {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) : C :=
  (limit (resolutionTower I)).homology 1

/-- The earned realization from the original H⁰ augmentation and Milnor injection. -/
abbrev realization {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    SequentialCoefficient.derivedOne.obj A ≅ homology I :=
  SequentialDerivedMilnor.resolutionRealizationIso I

/-- The connecting morphism with the actual resolution-limit homology as target. -/
def connecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) : limit S.X₃ ⟶ homology I :=
  SequentialConnecting.connecting S hS ≫ (realization I).hom

/-- The resolution reading recovers precisely the original native connecting map. -/
@[reassoc, simp]
theorem connecting_read (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) :
    connecting S hS I ≫ (realization I).inv = SequentialConnecting.connecting S hS := by
  rw [connecting, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The connecting morphism is the same Milnor realization after its literal
first-derived-limit value has been computed. -/
@[reassoc]
theorem connecting_factorization (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) :
    SequentialConnecting.connecting S hS ≫
      SequentialDerivedMilnor.resolutionRealization I = connecting S hS I := rfl

/-- Every compatible middle-tower lift is killed by the actual homology connecting map. -/
theorem limitMap_connecting_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) : limMap S.g ≫ connecting S hS I = 0 := by
  rw [connecting, ← Category.assoc, SequentialConnecting.limitMap_connecting_zero,
    CategoryTheory.Limits.zero_comp]

/-- A compatible morphism of systems and actual resolution lift gives the
connecting square in the original limit-complex homology objects. -/
@[reassoc]
theorem connecting_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (a : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (I : InjectiveResolution S.X₁) (J : InjectiveResolution T.X₁)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a.τ₁ ≫ J.ι.f 0) :
    connecting S hS I ≫ homologyMap (limMap (resolutionTowerMap φ)) 1 =
      limMap a.τ₃ ≫ connecting T hT J := by
  change (SequentialConnecting.connecting S hS ≫
      SequentialDerivedMilnor.resolutionRealization I) ≫ _ = _
  rw [Category.assoc, ← SequentialDerivedMilnor.resolutionRealization_naturality
    a.τ₁ I J φ hφ, ← Category.assoc, SequentialConnecting.connecting_naturality,
    Category.assoc]; rfl

/-- Zero in these homology coordinates is equivalent to zero in the original
first derived limit. -/
theorem connecting_zero_iff (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) :
    connecting S hS I = 0 ↔ SequentialConnecting.connecting S hS = 0 := by
  constructor
  · intro h
    have hr := connecting_read S hS I
    rw [h, CategoryTheory.Limits.zero_comp] at hr
    exact hr.symm
  · intro h
    rw [connecting, h, CategoryTheory.Limits.zero_comp]

/-- An epimorphic actual map of inverse limits forces the connecting morphism
to vanish. The premise refers to the limit map, rather than degreewise epimorphy. -/
theorem connecting_zero_of_epi_limitMap (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [Epi (limMap S.g)] : SequentialConnecting.connecting S hS = 0 := by
  apply (cancel_epi (limMap S.g)).1
  rw [SequentialConnecting.limitMap_connecting_zero, CategoryTheory.Limits.comp_zero]

/-- A section of the quotient as an actual tower morphism gives a section after
inverse limit and hence a zero connecting morphism. -/
theorem connecting_zero_of_tower_section (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) :
    SequentialConnecting.connecting S hS = 0 := by
  have hl : limMap s ≫ limMap S.g = 𝟙 (limit S.X₃) := by
    change (lim (J := ℕᵒᵖ) (C := C)).map s ≫ (lim (J := ℕᵒᵖ) (C := C)).map S.g = _
    rw [← Functor.map_comp, hs, Functor.map_id]
  calc
    SequentialConnecting.connecting S hS =
        𝟙 (limit S.X₃) ≫ SequentialConnecting.connecting S hS := by
      rw [Category.id_comp]
    _ = (limMap s ≫ limMap S.g) ≫ SequentialConnecting.connecting S hS := by rw [hl]
    _ = 0 := by
      rw [Category.assoc, SequentialConnecting.limitMap_connecting_zero,
        CategoryTheory.Limits.comp_zero]

/-- A nonzero connecting morphism rules out an actual tower section of the
quotient, even when every degree has a splitting. -/
theorem no_tower_section_of_connecting_ne_zero (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hδ : SequentialConnecting.connecting S hS ≠ 0) :
    ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  rintro ⟨s, hs⟩
  exact hδ (connecting_zero_of_tower_section S hS s hs)

section ChosenResolutions

/-- The native chosen injective resolution, viewed as its actual coefficient tower. -/
abbrev chosenTower (A : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ CochainComplex C ℕ :=
  resolutionTower (injectiveResolution A)

/-- The actual homology map of the native descent between chosen resolutions. -/
def chosenMap {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    homology (injectiveResolution A) ⟶ homology (injectiveResolution B) :=
  homologyMap (limMap (resolutionTowerMap
    (InjectiveResolution.desc a (injectiveResolution B) (injectiveResolution A)))) 1

/-- The original derived map agrees with the actual homology map of native descent. -/
@[reassoc]
theorem chosenMap_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    SequentialCoefficient.derivedOne.map a ≫ (realization (injectiveResolution B)).hom =
      (realization (injectiveResolution A)).hom ≫ chosenMap a :=
  SequentialDerivedMilnor.resolutionRealization_naturality a
    (injectiveResolution A) (injectiveResolution B)
    (InjectiveResolution.desc a (injectiveResolution B) (injectiveResolution A))
    (InjectiveResolution.desc_commutes_zero a (injectiveResolution B) (injectiveResolution A))

/-- Any actual lift of the same tower map gives this same limit-homology map. -/
theorem chosenMap_eq_of_lift {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (φ : (injectiveResolution A).cocomplex ⟶ (injectiveResolution B).cocomplex)
    (hφ : (injectiveResolution A).ι.f 0 ≫ φ.f 0 = a ≫ (injectiveResolution B).ι.f 0) :
    homologyMap (limMap (resolutionTowerMap φ)) 1 = chosenMap a := by
  apply (cancel_epi (realization (injectiveResolution A)).hom).1
  rw [← SequentialDerivedMilnor.resolutionRealization_naturality
    a (injectiveResolution A) (injectiveResolution B) φ hφ, chosenMap_naturality]

/-- Native descent induces identity on the actual resolution-limit homology. -/
@[simp]
theorem chosenMap_id (A : ℕᵒᵖ ⥤ C) : chosenMap (𝟙 A) = 𝟙 _ := by
  apply (cancel_epi (realization (injectiveResolution A)).hom).1
  rw [← chosenMap_naturality, Functor.map_id, Category.id_comp, Category.comp_id]

/-- The homology of native descents composes strictly, as earned by the actual
Milnor realization rather than by assuming functorial cochain choices. -/
@[reassoc]
theorem chosenMap_comp {A B E : ℕᵒᵖ ⥤ C} (a : A ⟶ B) (b : B ⟶ E) :
    chosenMap (a ≫ b) = chosenMap a ≫ chosenMap b := by
  apply (cancel_epi (realization (injectiveResolution A)).hom).1
  calc
    _ = SequentialCoefficient.derivedOne.map (a ≫ b) ≫
        (realization (injectiveResolution E)).hom := by rw [chosenMap_naturality]
    _ = SequentialCoefficient.derivedOne.map a ≫ SequentialCoefficient.derivedOne.map b ≫
        (realization (injectiveResolution E)).hom := by rw [Functor.map_comp, Category.assoc]
    _ = SequentialCoefficient.derivedOne.map a ≫
        (realization (injectiveResolution B)).hom ≫ chosenMap b := by
      rw [chosenMap_naturality]
    _ = _ := by rw [chosenMap_naturality_assoc]

/-- The actual H¹ of chosen inverse-resolution limits, with the homology maps
of native descents as its maps. -/
def chosenHomologyFunctor : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj A := homology (injectiveResolution A)
  map a := chosenMap a
  map_id := chosenMap_id
  map_comp := chosenMap_comp

/-- The actual first derived limit is naturally isomorphic to this concrete
resolution-limit homology functor. -/
def chosenRealizationNatIso : SequentialCoefficient.derivedOne ≅
    chosenHomologyFunctor (C := C) :=
  NatIso.ofComponents (fun A => realization (injectiveResolution A))
    (fun a => chosenMap_naturality a)

end ChosenResolutions

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- The actual derived coefficient map, in the earned resolution-homology
coordinates at its source and target. -/
def coefficientComparison {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    (J : InjectiveResolution (A ⋙ F)) : F.obj (homology I) ⟶ homology J :=
  F.map (realization I).inv ≫ SequentialCoefficient.comparison F A ≫ (realization J).hom

/-- The defining coordinate equation is the original first-derived coefficient
comparison; its two realization isomorphisms are proved, not supplied inputs. -/
@[reassoc]
theorem coefficientComparison_read {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    (J : InjectiveResolution (A ⋙ F)) :
    F.map (realization I).hom ≫ coefficientComparison F I J ≫ (realization J).inv =
      SequentialCoefficient.comparison F A := by
  have hI : F.map (realization I).hom ≫ F.map (realization I).inv = 𝟙 _ :=
    (F.mapIso (realization I)).hom_inv_id
  calc
    _ = (F.map (realization I).hom ≫ F.map (realization I).inv) ≫
        SequentialCoefficient.comparison F A ≫
          ((realization J).hom ≫ (realization J).inv) := by
      simp only [coefficientComparison, Category.assoc]
    _ = _ := by rw [hI, Iso.hom_inv_id, Category.id_comp, Category.comp_id]

/-- The comparison is invertible when the particular tower product is preserved. -/
instance coefficientComparison_isIso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    (J : InjectiveResolution (A ⋙ F))
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    IsIso (coefficientComparison F I J) := by
  dsimp only [coefficientComparison]
  infer_instance

/-- Naturality fixes actual cochain lifts at both coefficient worlds and their
literal augmentation squares. -/
@[reassoc]
theorem coefficientComparison_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (I' : InjectiveResolution (A ⋙ F)) (J' : InjectiveResolution (B ⋙ F))
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0)
    (ψ : I'.cocomplex ⟶ J'.cocomplex)
    (hψ : I'.ι.f 0 ≫ ψ.f 0 = Functor.whiskerRight a F ≫ J'.ι.f 0) :
    F.map (homologyMap (limMap (resolutionTowerMap φ)) 1) ≫
        coefficientComparison F J J' =
      coefficientComparison F I I' ≫ homologyMap (limMap (resolutionTowerMap ψ)) 1 := by
  calc
    _ = F.map (homologyMap (limMap (resolutionTowerMap φ)) 1 ≫ (realization J).inv) ≫
        SequentialCoefficient.comparison F B ≫ (realization J').hom := by
      simp only [coefficientComparison, F.map_comp, Category.assoc]
    _ = F.map ((realization I).inv ≫ SequentialCoefficient.derivedOne.map a) ≫
        SequentialCoefficient.comparison F B ≫ (realization J').hom := by
      rw [SequentialDerivedMilnor.resolutionRealizationIso_inv_naturality a I J φ hφ]
    _ = F.map (realization I).inv ≫ F.map (SequentialCoefficient.derivedOne.map a) ≫
        SequentialCoefficient.comparison F B ≫ (realization J').hom := by
      simp only [F.map_comp, Category.assoc]
    _ = F.map (realization I).inv ≫ SequentialCoefficient.comparison F A ≫
        SequentialCoefficient.derivedOne.map (Functor.whiskerRight a F) ≫
          (realization J').hom := by
      rw [SequentialCoefficient.comparison_naturality_assoc]
    _ = F.map (realization I).inv ≫ SequentialCoefficient.comparison F A ≫
        (realization I').hom ≫ homologyMap (limMap (resolutionTowerMap ψ)) 1 := by
      rw [SequentialDerivedMilnor.resolutionRealization_naturality
        (Functor.whiskerRight a F) I' J' ψ hψ]
    _ = _ := by simp only [coefficientComparison, Category.assoc]

/-- The coefficient comparison for the native chosen resolutions. -/
def chosenCoefficientComparison (A : ℕᵒᵖ ⥤ C) :
    F.obj ((chosenHomologyFunctor (C := C)).obj A) ⟶
      (chosenHomologyFunctor (C := D)).obj (A ⋙ F) :=
  coefficientComparison F (injectiveResolution A) (injectiveResolution (A ⋙ F))

/-- These actual resolution-limit comparisons form a natural transformation. -/
def chosenCoefficientNatTrans : chosenHomologyFunctor (C := C) ⋙ F ⟶
    SequentialCoefficient.towerFunctor F ⋙ chosenHomologyFunctor (C := D) where
  app := chosenCoefficientComparison F
  naturality {A B} a := coefficientComparison_naturality F a
    (injectiveResolution A) (injectiveResolution B)
    (injectiveResolution (A ⋙ F)) (injectiveResolution (B ⋙ F))
    (InjectiveResolution.desc a (injectiveResolution B) (injectiveResolution A))
    (InjectiveResolution.desc_commutes_zero a (injectiveResolution B) (injectiveResolution A))
    (InjectiveResolution.desc (Functor.whiskerRight a F)
      (injectiveResolution (B ⋙ F)) (injectiveResolution (A ⋙ F)))
    (InjectiveResolution.desc_commutes_zero (Functor.whiskerRight a F)
      (injectiveResolution (B ⋙ F)) (injectiveResolution (A ⋙ F)))

/-- The whole functor comparison retains the original derived coefficient map. -/
@[reassoc]
theorem chosenCoefficientNatTrans_read (A : ℕᵒᵖ ⥤ C) :
    F.map ((chosenRealizationNatIso (C := C)).hom.app A) ≫
        (chosenCoefficientNatTrans F).app A ≫
          (chosenRealizationNatIso (C := D)).inv.app (A ⋙ F) =
      SequentialCoefficient.comparison F A :=
  coefficientComparison_read F (injectiveResolution A) (injectiveResolution (A ⋙ F))

/-- A transformation of coefficient functors is natural in resolution homology
when its actual induced tower map is lifted through the target resolutions. -/
@[reassoc]
theorem coefficientComparison_coefficient_naturality (G : C ⥤ D) [G.Additive]
    [PreservesFiniteColimits G] (α : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    (I : InjectiveResolution A) (J : InjectiveResolution (A ⋙ F))
    (K : InjectiveResolution (A ⋙ G)) (ψ : J.cocomplex ⟶ K.cocomplex)
    (hψ : J.ι.f 0 ≫ ψ.f 0 = SequentialCoefficient.coefficientTowerMap A α ≫ K.ι.f 0) :
    α.app (homology I) ≫ coefficientComparison G I K =
      coefficientComparison F I J ≫ homologyMap (limMap (resolutionTowerMap ψ)) 1 := by
  apply (cancel_epi (F.map (realization I).hom)).1
  have hG : G.map (realization I).hom ≫ G.map (realization I).inv = 𝟙 _ :=
    (G.mapIso (realization I)).hom_inv_id
  have hF : F.map (realization I).hom ≫ F.map (realization I).inv = 𝟙 _ :=
    (F.mapIso (realization I)).hom_inv_id
  calc
    _ = α.app (SequentialCoefficient.derivedOne.obj A) ≫
        G.map (realization I).hom ≫ coefficientComparison G I K := by
      rw [← Category.assoc, α.naturality, Category.assoc]
    _ = α.app (SequentialCoefficient.derivedOne.obj A) ≫
        SequentialCoefficient.comparison G A ≫ (realization K).hom := by
      calc
        _ = α.app (SequentialCoefficient.derivedOne.obj A) ≫
            (G.map (realization I).hom ≫ G.map (realization I).inv) ≫
              SequentialCoefficient.comparison G A ≫ (realization K).hom := by
          simp only [coefficientComparison, Category.assoc]
        _ = _ := by rw [hG, Category.id_comp]
    _ = SequentialCoefficient.comparison F A ≫
        SequentialCoefficient.derivedOne.map (SequentialCoefficient.coefficientTowerMap A α) ≫
          (realization K).hom := by
      rw [SequentialCoefficient.comparison_coefficient_naturality_assoc]
    _ = SequentialCoefficient.comparison F A ≫ (realization J).hom ≫
        homologyMap (limMap (resolutionTowerMap ψ)) 1 := by
      rw [SequentialDerivedMilnor.resolutionRealization_naturality
        (SequentialCoefficient.coefficientTowerMap A α) J K ψ hψ]
    _ = _ := by
      calc
        _ = (F.map (realization I).hom ≫ F.map (realization I).inv) ≫
            SequentialCoefficient.comparison F A ≫ (realization J).hom ≫
              homologyMap (limMap (resolutionTowerMap ψ)) 1 := by rw [hF, Category.id_comp]
        _ = _ := by simp only [coefficientComparison, Category.assoc]

variable [PreservesFiniteLimits F]

/-- The coefficient square for the homology connecting map follows from the
native snake coefficient equation and the two actual Milnor realizations. -/
@[reassoc]
theorem connecting_coefficientComparison (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (I : InjectiveResolution S.X₁)
    (J : InjectiveResolution (S.X₁ ⋙ F)) :
    F.map (connecting S hS I) ≫ coefficientComparison F I J =
      SequentialConnectingCoefficients.limitMap F S.X₃ ≫
        connecting (SequentialConnectingCoefficients.mappedSystem F S)
          (SequentialConnectingCoefficients.mappedSystem_shortExact F S hS) J := by
  have hI : F.map (realization I).hom ≫ F.map (realization I).inv = 𝟙 _ :=
    (F.mapIso (realization I)).hom_inv_id
  calc
    _ = F.map (SequentialConnecting.connecting S hS) ≫
        (F.map (realization I).hom ≫ F.map (realization I).inv) ≫
          SequentialCoefficient.comparison F S.X₁ ≫ (realization J).hom := by
      simp only [connecting, coefficientComparison, F.map_comp, Category.assoc]
    _ = F.map (SequentialConnecting.connecting S hS) ≫
        SequentialCoefficient.comparison F S.X₁ ≫ (realization J).hom := by
      rw [hI, Category.id_comp]
    _ = _ := by
      rw [SequentialConnectingCoefficients.connecting_comparison_assoc]; rfl

/-- Compatible system maps remain natural after the coefficient-homology
comparison, with the actual target resolution cochain lift. -/
@[reassoc]
theorem connecting_sequence_coefficient {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (a : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (I : InjectiveResolution S.X₁) (J : InjectiveResolution (S.X₁ ⋙ F))
    (K : InjectiveResolution (T.X₁ ⋙ F)) (ψ : J.cocomplex ⟶ K.cocomplex)
    (hψ : J.ι.f 0 ≫ ψ.f 0 = Functor.whiskerRight a.τ₁ F ≫ K.ι.f 0) :
    F.map (connecting S hS I) ≫ coefficientComparison F I J ≫
        homologyMap (limMap (resolutionTowerMap ψ)) 1 =
      SequentialConnectingCoefficients.limitMap F S.X₃ ≫
        limMap (Functor.whiskerRight a.τ₃ F) ≫
          connecting (SequentialConnectingCoefficients.mappedSystem F T)
            (SequentialConnectingCoefficients.mappedSystem_shortExact F T hT) K := by
  rw [connecting_coefficientComparison_assoc]
  exact congrArg (fun f => SequentialConnectingCoefficients.limitMap F S.X₃ ≫ f)
    (connecting_naturality (SequentialConnectingCoefficients.mappedSystemMap F a)
      (SequentialConnectingCoefficients.mappedSystem_shortExact F S hS)
      (SequentialConnectingCoefficients.mappedSystem_shortExact F T hT) J K ψ hψ)

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  [HasCountableProducts E] [CountableAB4Star E] [HasLimitsOfShape ℕᵒᵖ E]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ E)]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteColimits G]

/-- Composition cancels the actual intermediate resolution realization and
retains the proved composition of first-derived coefficient comparisons. -/
@[reassoc]
theorem coefficientComparison_composition {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution (A ⋙ F))
    (K : InjectiveResolution ((A ⋙ F) ⋙ G)) :
    coefficientComparison (F ⋙ G) I K =
      G.map (coefficientComparison F I J) ≫ coefficientComparison G J K := by
  have hJ : G.map (realization J).hom ≫ G.map (realization J).inv = 𝟙 _ :=
    (G.mapIso (realization J)).hom_inv_id
  calc
    _ = G.map (F.map (realization I).inv) ≫ G.map (SequentialCoefficient.comparison F A) ≫
        SequentialCoefficient.comparison G (A ⋙ F) ≫ (realization K).hom := by
      simp only [coefficientComparison, Functor.comp_map,
        SequentialCoefficient.comparison_composition, Category.assoc]
    _ = G.map (F.map (realization I).inv) ≫ G.map (SequentialCoefficient.comparison F A) ≫
        (G.map (realization J).hom ≫ G.map (realization J).inv) ≫
          SequentialCoefficient.comparison G (A ⋙ F) ≫ (realization K).hom := by
      rw [hJ, Category.id_comp]
    _ = _ := by simp only [coefficientComparison, G.map_comp, Category.assoc]

end Composition

end Coefficients

end HomologicalComplex.SequentialResolutionConnecting
