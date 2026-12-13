/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModelZeroEdges
public import MathlibExtTest.Algebra.Homology.CartanEilenberg.IntegerZeroColumnUnit

/-!
# Given-Q integer classes on the full CE model functor

The actual scalar-three complex map has the scalar-three bicomplex lift
with its proved augmentation square. On the supplied `ℤ/4` CE record the
native model functor therefore acts by three on every ordinary RpHq term
and its actual second page. The independent coefficient-two transformation
commutes with it on the full sequence and all total-H degrees. The literal
early unit reads six in both orders, and the standard zero edge retains the
joint square. No CE record is selected or output model certified here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.SpecifiedCE
open MathlibExtTest.CartanEilenberg.IntegerZeroColumnUnit

namespace MathlibExtTest.CartanEilenberg.IntegerModelFunctorTests

private theorem rightDerived_map_scalar_id {C D : Type*} [Category* C] [Abelian C]
    [HasInjectiveResolutions C] [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (z : ℤ) (p : ℕ) (X : C) : (F.rightDerived p).map (z • 𝟙 X) =
      z • 𝟙 ((F.rightDerived p).obj X) := by
  let I := injectiveResolution X
  let φ : I.cocomplex ⟶ I.cocomplex := z • 𝟙 I.cocomplex
  have hφ : I.ι.f 0 ≫ φ.f 0 = (z • 𝟙 X) ≫ I.ι.f 0 := by
    change I.ι.f 0 ≫ (z • 𝟙 (I.cocomplex.X 0)) = (z • 𝟙 X) ≫ I.ι.f 0
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (z • 𝟙 X) I I φ hφ F p
  apply (cancel_mono (I.isoRightDerivedObj F p).hom).1
  simpa only [φ, Functor.comp_map, Functor.map_zsmul, Functor.map_id,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp] using h

local notation "F" => (𝟭 (ModuleCat ℤ))
local notation "P" => commonTotalModels F F

variable (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt complex)
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

/-- Retain the actual supplied complex and native CE record as model data. -/
def model : Models (ModuleCat ℤ) := { complex := complex, resolution := Q }

/-- The common structural domain contains both copies of the actual identity coefficient total. -/
def modelObject : P.FullSubcategory :=
  { obj := model Q, property := ⟨inferInstance, inferInstance⟩ }

/-- The nonidentity complex endomorphism is literal scalar multiplication by three. -/
def complexThree : complex ⟶ complex := (3 : ℤ) • 𝟙 complex

/-- The actual CE lift is the same scalar on the supplied bicomplex. -/
def liftThree : Q.bicomplex ⟶ Q.bicomplex := (3 : ℤ) • 𝟙 Q.bicomplex

/-- The scalar lift satisfies the ORIGINAL CE augmentation square. -/
theorem liftThree_augmentation : colZeroMap (liftThree Q) ≫ Q.aug = Q.aug ≫
    (HomologicalComplex.opFunctor (ModuleCat ℤ) (.up ℤ)).map complexThree.op := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((3 : ℤ) • 𝟙 ((Q.bicomplex.X i).X 0)) ≫ Q.aug.f i =
    Q.aug.f i ≫ ((3 : ℤ) • 𝟙 (complex.op.X i))
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- Package the given maps and proved tie as the actual native model morphism. -/
def modelThree : modelObject Q ⟶ modelObject Q :=
  ObjectProperty.homMk (homOfLift complexThree (liftThree Q) (liftThree_augmentation Q))

/-- Its complex projection is the supplied scalar-three endomorphism. -/
theorem modelThree_complex : (complexFunctor (ModuleCat ℤ)).map (modelThree Q).hom =
    complexThree := complexFunctor_homOfLift _ _ _

/-- Every ordinary RpHq model term sees the actual scalar-three complex map. -/
theorem ordinaryThree (p : ℕ) (q : ℤ) :
    (ordinaryDegreeFunctor P F p q).map (modelThree Q) =
      (3 : ℤ) • 𝟙 ((ordinaryDegreeFunctor P F p q).obj (modelObject Q)) := by
  change (F.rightDerived p).map (homologyMap
    ((complexFunctor (ModuleCat ℤ)).map (modelThree Q).hom) q) = _
  rw [modelThree_complex]
  change (F.rightDerived p).map
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.up ℤ) q).map ((3 : ℤ) • 𝟙 complex)) = _
  rw [Functor.map_zsmul, Functor.map_id, rightDerived_map_scalar_id]

/-- The genuine model-page functor has the same scalar-three action under its standard chart. -/
theorem pageThree (p : ℕ) (q : ℤ) :
    (pageTermFunctor P F 2 (by omega) ((p : ℤ), q)).map (modelThree Q) =
      (3 : ℤ) • 𝟙 ((pageTermFunctor P F 2 (by omega) ((p : ℤ), q)).obj (modelObject Q)) := by
  let e := (secondPageNatIso P F p q).app (modelObject Q)
  apply (cancel_mono e.hom).1
  have h := (secondPageNatIso P F p q).hom.naturality (modelThree Q)
  rw [ordinaryThree] at h
  simpa only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp] using h

/-- The coefficient map is the actual full-model page transformation at scalar two. -/
def coefficientTwo :
    (pageTermFunctor P F 2 (by omega) (0, 0)).obj (modelObject Q) ⟶
      (pageTermFunctor P F 2 (by omega) (0, 0)).obj (modelObject Q) :=
  (pageCoefficient P ((2 : ℤ) • 𝟙 F) 2 (by omega) (0, 0)).app (modelObject Q)

/-- It is the independent native coefficient map used by the original raw unit fixture. -/
theorem coefficientTwo_fixture : coefficientTwo Q = coefficientMap Q 2 := rfl

/-- The full-model coefficient transformation reads TWO before any complex map is applied. -/
theorem coefficientTwo_model_read : reader Q (coefficientTwo Q (earlyClass Q)) = (2 : ZMod 4) := by
  rw [coefficientTwo_fixture]
  exact coefficientTwo_read Q

/-- The genuine model complex-three map independently reads THREE on the original raw unit. -/
theorem modelThree_read : reader Q
  ((pageTermFunctor P F 2 (by omega) (0, 0)).map (modelThree Q) (earlyClass Q)) = (3 : ZMod 4) := by
  rw [pageThree]
  change (reader Q).hom ((3 : ℤ) • earlyClass Q) = (3 : ZMod 4)
  rw [map_zsmul, earlyClass_read]
  exact (by decide : (3 : ℤ) • (1 : ZMod 4) = 3)

/-- The actual full-sequence complex and coefficient maps commute on this given CE model. -/
theorem fullSequence_two_three :
    (fullSpectralSequenceFunctor P F).map (modelThree Q) ≫
        (fullSequenceCoefficient P ((2 : ℤ) • 𝟙 F)).app (modelObject Q) =
      (fullSequenceCoefficient P ((2 : ℤ) • 𝟙 F)).app (modelObject Q) ≫
        (fullSpectralSequenceFunctor P F).map (modelThree Q) :=
  (fullSequenceCoefficient P ((2 : ℤ) • 𝟙 F)).naturality (modelThree Q)

/-- The same actual square holds in EVERY integer total-H degree. -/
theorem totalH_two_three (n : ℤ) :
    (hypercohomologyDegreeFunctor P F n).map (modelThree Q) ≫
        (hypercohomologyCoefficient P ((2 : ℤ) • 𝟙 F) n).app (modelObject Q) =
      (hypercohomologyCoefficient P ((2 : ℤ) • 𝟙 F) n).app (modelObject Q) ≫
        (hypercohomologyDegreeFunctor P F n).map (modelThree Q) :=
  (hypercohomologyCoefficient P ((2 : ℤ) • 𝟙 F) n).naturality (modelThree Q)

/-- Apply the coefficient-two map BEFORE the actual model complex-three map to the raw unit. -/
def twoThenThree : (pageTermFunctor P F 2 (by omega) (0, 0)).obj (modelObject Q) :=
  (pageTermFunctor P F 2 (by omega) (0, 0)).map (modelThree Q)
    (coefficientTwo Q (earlyClass Q))

/-- The independent native raw unit reads six, a nonzero residue modulo four. -/
theorem twoThenThree_read : reader Q (twoThenThree Q) = (6 : ZMod 4) := by
  dsimp only [twoThenThree]
  rw [pageThree, coefficientTwo_fixture]
  change (reader Q).hom ((3 : ℤ) • coefficientMap Q 2 (earlyClass Q)) = (6 : ZMod 4)
  rw [map_zsmul, coefficientTwo_read]
  exact (by decide : (3 : ℤ) • (2 : ZMod 4) = 6)

/-- The two orders are the SAME actual page class by naturality, not a supplied map certificate. -/
theorem threeThenTwo_eq : coefficientTwo Q
      ((pageTermFunctor P F 2 (by omega) (0, 0)).map (modelThree Q) (earlyClass Q)) =
    twoThenThree Q := by
  have h := congrArg (fun f => f (earlyClass Q))
    ((pageCoefficient P ((2 : ℤ) • 𝟙 F) 2 (by omega) (0, 0)).naturality (modelThree Q))
  simpa only [twoThenThree, coefficientTwo, ModuleCat.comp_apply] using h

/-- The combined actual coefficient/complex map does not kill the raw unit. -/
theorem twoThenThree_nonzero : twoThenThree Q ≠ 0 := by
  intro h
  have hr := twoThenThree_read Q
  rw [h] at hr
  change (reader Q).hom 0 = (6 : ZMod 4) at hr
  rw [map_zero] at hr
  exact (by decide : (0 : ZMod 4) ≠ 6) hr

/-- The STANDARD ordinary endpoint has its native degree-zero and single-complex coordinate. -/
def ordinaryReader : (ordinaryDegreeFunctor P F 0 0).obj (modelObject Q) ⟶ coefficient :=
  F.rightDerivedZeroIsoSelf.hom.app (complex.homology 0) ≫
    (singleObjHomologySelfIso (.up ℤ) 0 coefficient).hom

/-- The actual ordinary coefficient-two map reads two
under this independently constructed coordinate. -/
theorem ordinaryCoefficientTwo_reader :
    (ordinaryCoefficient P ((2 : ℤ) • 𝟙 F) 0 0).app (modelObject Q) ≫ ordinaryReader Q =
      ordinaryReader Q ≫ (2 : ℤ) • 𝟙 coefficient := by
  apply (cancel_epi (Q.secondFamilyPageTwoDerivedIso F 0 0).hom).1
  have h := congrArg (fun η => η.app (modelObject Q))
    (secondPageNatIso_coefficient P ((2 : ℤ) • 𝟙 F) 0 0)
  change coefficientTwo Q ≫ (Q.secondFamilyPageTwoDerivedIso F 0 0).hom =
    (Q.secondFamilyPageTwoDerivedIso F 0 0).hom ≫
      (ordinaryCoefficient P ((2 : ℤ) • 𝟙 F) 0 0).app (modelObject Q) at h
  rw [← Category.assoc, ← h, Category.assoc]
  simpa only [ordinaryReader, reader, coefficientTwo_fixture,
    CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoZeroCoefficientIso,
    Iso.trans_hom, Category.assoc] using coefficientMap_reader Q 2

/-- The actual total-H/model and coefficient maps retain the STANDARD R0 edge joint square. -/
theorem standardEdge_two_three :
    ((hypercohomologyDegreeFunctor P F 0).map (modelThree Q) ≫
        (hypercohomologyCoefficient P ((2 : ℤ) • 𝟙 F) 0).app (modelObject Q)) ≫
          (zeroColumnModelEdge P F 0).app (modelObject Q) =
      (zeroColumnModelEdge P F 0).app (modelObject Q) ≫
        (ordinaryDegreeFunctor P F 0 0).map (modelThree Q) ≫
          (ordinaryCoefficient P ((2 : ℤ) • 𝟙 F) 0 0).app (modelObject Q) :=
  zeroColumnModelEdge_both P ((2 : ℤ) • 𝟙 F) 0 (modelThree Q)

/-- The ACTUAL joint total-H edge has scalar-six STANDARD R0 residue readout. -/
theorem standardEdge_six_readout :
    (((hypercohomologyDegreeFunctor P F 0).map (modelThree Q) ≫
        (hypercohomologyCoefficient P ((2 : ℤ) • 𝟙 F) 0).app (modelObject Q)) ≫
          (zeroColumnModelEdge P F 0).app (modelObject Q)) ≫ ordinaryReader Q =
      (zeroColumnModelEdge P F 0).app (modelObject Q) ≫ ordinaryReader Q ≫
        (6 : ℤ) • 𝟙 coefficient := by
  rw [standardEdge_two_three]
  simp only [Category.assoc]
  rw [ordinaryCoefficientTwo_reader, ordinaryThree]
  have h6 : (2 : ℤ) * 3 = 6 := by decide
  have h6' : (3 : ℤ) * 2 = 6 := by decide
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp, Category.comp_id, smul_smul, h6, h6']

end MathlibExtTest.CartanEilenberg.IntegerModelFunctorTests
