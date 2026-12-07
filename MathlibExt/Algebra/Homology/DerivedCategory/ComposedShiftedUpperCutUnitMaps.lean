/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedTailAmplitudeBoundaryObjects

/-!
# Original upper-cut maps and sequential derived units

The map between two cochain upper cuts is constructed from native truncation
and the inclusion at the smaller cut. Its strict support earns invertibility
of the intermediate inclusion. Native inclusion naturality gives the cut-map
composition law, and the existing cochain-to-derived chart identifies this
map with the native derived truncation transformation.

The same original map then preserves the actual sequential cochain and
cohomology units, with the shift remaining inside both truncations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The actual map from a smaller smart upper cut into a larger one. -/
def nativeUpperCutTransition (K : CochainComplex C ℤ) (b c : ℤ) (h : b ≤ c) :
    K.truncLE b ⟶ K.truncLE c := by
  letI : (K.truncLE b).IsStrictlyLE c := (K.truncLE b).isStrictlyLE_of_le b c h
  exact inv ((K.truncLE b).ιTruncLE c) ≫ truncLEMap (K.ιTruncLE b) c

/-- The transition retains the original native inclusion. -/
@[reassoc]
theorem nativeUpperCutTransition_inclusion (K : CochainComplex C ℤ)
    (b c : ℤ) (h : b ≤ c) :
    nativeUpperCutTransition K b c h ≫ K.ιTruncLE c = K.ιTruncLE b := by
  letI : (K.truncLE b).IsStrictlyLE c := (K.truncLE b).isStrictlyLE_of_le b c h
  dsimp only [nativeUpperCutTransition]
  rw [Category.assoc, ιTruncLE_naturality, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

/-- Original cochain morphisms commute with the same two-cut transition. -/
@[reassoc]
theorem nativeUpperCutTransition_naturality {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (b c : ℤ) (h : b ≤ c) :
    truncLEMap f b ≫ nativeUpperCutTransition L b c h =
      nativeUpperCutTransition K b c h ≫ truncLEMap f c := by
  apply (cancel_mono (L.ιTruncLE c)).1
  rw [Category.assoc, nativeUpperCutTransition_inclusion, ιTruncLE_naturality,
    Category.assoc, ιTruncLE_naturality, ← Category.assoc,
    nativeUpperCutTransition_inclusion]

/-- The actual upper-cut maps compose in the native order. -/
@[reassoc]
theorem nativeUpperCutTransition_trans (K : CochainComplex C ℤ)
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    nativeUpperCutTransition K a b hab ≫ nativeUpperCutTransition K b c hbc =
      nativeUpperCutTransition K a c (hab.trans hbc) := by
  apply (cancel_mono (K.ιTruncLE c)).1
  rw [Category.assoc, nativeUpperCutTransition_inclusion,
    nativeUpperCutTransition_inclusion, nativeUpperCutTransition_inclusion]

variable [HasDerivedCategory.{wC} C]

local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- The existing native chart identifies the original cut map with derived truncation. -/
@[reassoc]
theorem nativeUpperCutTransition_derived_square (K : CochainComplex C ℤ)
    (b c : ℤ) (h : b ≤ c) :
    DerivedCategory.Q.map (nativeUpperCutTransition K b c h) ≫
        (upperTruncationDerivedIso K c).hom =
      (upperTruncationDerivedIso K b).hom ≫
        (t.natTransTruncLEOfLE b c h).app (DerivedCategory.Q.obj K) := by
  letI : (DerivedCategory.Q.obj (K.truncLE b)).IsLE c :=
    t.isLE_of_le _ b c h
  apply t.to_truncLE_obj_ext
  rw [Category.assoc, upperTruncationDerivedIso_inclusion,
    ← DerivedCategory.Q.map_comp, nativeUpperCutTransition_inclusion,
    Category.assoc, t.natTransTruncLEOfLE_ι_app,
    upperTruncationDerivedIso_inclusion]

/-- Both cut charts retain the original shift inside truncation. -/
@[reassoc]
theorem nativeShiftedUpperCutTransition_derived_square
    (A : CochainComplex C ℤ) (s b c : ℤ) (h : b ≤ c) :
    DerivedCategory.Q.map (nativeUpperCutTransition (A⟦s⟧) b c h) ≫
        (shiftedUpperTruncationDerivedIso A s c).hom =
      (shiftedUpperTruncationDerivedIso A s b).hom ≫
        (t.natTransTruncLEOfLE b c h).app ((DerivedCategory.Q.obj A)⟦s⟧) := by
  dsimp only [shiftedUpperTruncationDerivedIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, nativeUpperCutTransition_derived_square, Category.assoc,
    (t.natTransTruncLEOfLE b c h).naturality]
  simp only [Category.assoc]

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

local notation "tC" => DerivedCategory.TStructure.t (C := C)
local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)
local notation "H" => DerivedCategory.homologyFunctor E

/-- The original two-cut morphism preserves both actual sequential cochain units. -/
@[reassoc]
theorem canonicalCompositeShiftedTailComplexUnit_cut_square
    (A : CochainComplex C ℤ) (s b c : ℤ) (h : b ≤ c) :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeUpperCutTransition (A⟦s⟧) b c h)) ≫
        canonicalCompositeShiftedTailComplexUnit F G A s c =
      canonicalCompositeShiftedTailComplexUnit F G A s b ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((tC.natTransTruncLEOfLE b c h).app ((DerivedCategory.Q.obj A)⟦s⟧)) := by
  dsimp only [canonicalCompositeShiftedTailComplexUnit]
  rw [← Category.assoc, canonicalCompositeComplexUnit_naturality,
    Category.assoc, ← Functor.map_comp,
    CochainComplex.nativeShiftedUpperCutTransition_derived_square, Functor.map_comp]
  simp only [Category.assoc]

/-- Native coefficient homology reads the same actual two-cut map and original units. -/
@[reassoc]
theorem canonicalCompositeShiftedTailCohomologyUnit_cut_square
    (A : CochainComplex C ℤ) (s b c n : ℤ) (h : b ≤ c) :
    HomologicalComplex.homologyMap
        (FGc.map (CochainComplex.nativeUpperCutTransition (A⟦s⟧) b c h)) n ≫
        canonicalCompositeShiftedTailCohomologyUnit F G A s c n =
      canonicalCompositeShiftedTailCohomologyUnit F G A s b n ≫
        (H n).map ((canonicalSequentialRightDerivedFunctor F G).map
          ((tC.natTransTruncLEOfLE b c h).app ((DerivedCategory.Q.obj A)⟦s⟧))) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map (CochainComplex.nativeUpperCutTransition (A⟦s⟧) b c h))
  dsimp only [canonicalCompositeShiftedTailCohomologyUnit]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeShiftedTailComplexUnit_cut_square, (H n).map_comp]
  simp only [Category.assoc]

variable {F G} {F' : C ⥤ D} [F'.Additive] {G' : D ⥤ E} [G'.Additive]
  (τ : F ⟶ F') (σ : G ⟶ G')

/-- The same two actual coefficient transformations preserve the original truncated cohomology units. -/
@[reassoc]
theorem canonicalCompositeShiftedTailCohomologyUnit_coefficient_naturality
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    HomologicalComplex.homologyMap
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app
          ((A⟦s⟧).truncLE b)) n ≫
        canonicalCompositeShiftedTailCohomologyUnit F' G' A s b n =
      canonicalCompositeShiftedTailCohomologyUnit F G A s b n ≫
        (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj (DerivedCategory.Q.obj A))) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app
      ((A⟦s⟧).truncLE b))
  dsimp only [canonicalCompositeShiftedTailCohomologyUnit]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeShiftedTailComplexUnit_coefficient_naturality, (H n).map_comp]
  simp only [Category.assoc]

end CategoryTheory.Functor
