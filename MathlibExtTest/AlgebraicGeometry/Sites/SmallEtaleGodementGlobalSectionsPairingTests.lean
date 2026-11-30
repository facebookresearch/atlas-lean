/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGodementGlobalSectionsPairing
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Global-section coordinates of Godement `H⁰` pairings

The base is `Spec ℝ` in universe zero. Coefficients are the distinct universe-one lifts of ℤ
and ℤ/4. Integral-sheaf maps from literal integer spans create global skyscraper sections
before applying the Godement unit, cycle lift and homology projection.

The new `H⁰` decoder is applied only to those formed classes. Tensor-stalk coordinates and
the skyscraper counits detect the actual coefficient product. The nonzero input 1 paired
with 3 gives 3 modulo four; negation gives 1, and the two coefficient actions by 2 and 3 give
2. The torsion class is nonzero and killed by four. No acyclicity, quasi-isomorphism or
comparison isomorphism is supplied as a fixture premise.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.DerivedSections
open scoped TensorProduct

namespace MathlibExtTest.SmallEtaleGodementGlobalSectionsPairing

private abbrev X := Spec (CommRingCat.of ℝ)
private def x₀ : X := ⟨⊥, inferInstance⟩
private abbrev geometric := smallEtaleCanonicalGeometricMorphism X x₀
private abbrev p := smallEtaleGeometricPointCommon.{0,1} geometric
private abbrev Cat := AddCommGrpCat.{1}
private abbrev I : Cat := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev M : Cat := AddCommGrpCat.of (ULift.{1} (ZMod 4))
private abbrev Sh := Sheaf X.smallEtaleTopology Cat
private abbrev sky (A : Cat) : Sh := p.skyscraperSheafFunctor.obj A
private abbrev Γ := Sheaf.Γ X.smallEtaleTopology Cat
private abbrev E := smallEtaleGlobalTerminalIso.{0,1} X
private abbrev T := Scheme.Etale.mk (𝟙 X)
private instance : Unique (p.fiber.obj T) := p.uniqueFiberObj T (identityEtaleIsTerminal X)
private abbrev tp : p.fiber.obj T := default

private def integerSpan (A : Cat) (a : A) : I ⟶ A := AddCommGrpCat.ofHom
  { toFun := fun n => n.down • a
    map_zero' := zero_smul ℤ a
    map_add' := fun n m => add_smul n.down m.down a }

private def terminalCoefficient (A : Cat) (a : A) : I ⟶ (sky A).obj.obj (op T) :=
  Pi.lift (fun _ : p.fiber.obj T => integerSpan A a)

private def integralMap (A : Cat) (a : A) : integralSheaf.{0,1} X ⟶ sky A :=
  ((constantSheafAdj X.smallEtaleTopology Cat (identityEtaleIsTerminal X)).homEquiv
    I (sky A)).symm (terminalCoefficient A a)

private def section (A : Cat) (a : A) : Γ.obj (sky A) :=
  integralHomSections.{0,1} X (sky A) (integralMap A a)

private lemma section_coordinate (A : Cat) (a : A) :
    Pi.π (fun _ : p.fiber.obj T => A) tp (E.hom.app (sky A) (section A a)) = a := by
  have h := ConcreteCategory.congr_hom (E.inv_hom_id_app (sky A))
    (integralHomTerminal.{0,1} X (sky A) (integralMap A a))
  change E.hom.app (sky A) (section A a) =
    integralHomTerminal.{0,1} X (sky A) (integralMap A a) at h
  rw [h]
  dsimp only [integralHomTerminal, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  change Pi.π (fun _ : p.fiber.obj T => A) tp
    (((constantSheafAdj X.smallEtaleTopology Cat (identityEtaleIsTerminal X)).homEquiv
      I (sky A))
      (((constantSheafAdj X.smallEtaleTopology Cat (identityEtaleIsTerminal X)).homEquiv
        I (sky A)).symm (terminalCoefficient A a)) (ULift.up (1 : ℤ))) = a
  rw [Equiv.apply_symm_apply]
  have hπ := ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun _ : p.fiber.obj T => integerSpan A a) tp) (ULift.up (1 : ℤ))
  change Pi.π (fun _ : p.fiber.obj T => A) tp
    (terminalCoefficient A a (ULift.up (1 : ℤ))) = (1 : ℤ) • a at hπ
  simpa only [one_smul] using hπ

private abbrev eSky (A : Cat) := (smallEtaleSkyscraperSectionsIso.{0,1} geometric).app A

private lemma section_skyscraper (A : Cat) (a : A) : (eSky A).hom (section A a) = a := by
  rw [smallEtaleSkyscraperSectionsIso_hom geometric A tp]
  exact section_coordinate A a

private lemma section_naturality {A B : Cat} (f : A ⟶ B) (a : A) :
    Γ.map (p.skyscraperSheafFunctor.map f) (section A a) = section B (f a) := by
  apply (eSky B).addCommGroupIsoToAddEquiv.injective
  have h := ConcreteCategory.congr_hom
    ((smallEtaleSkyscraperSectionsIso.{0,1} geometric).hom.naturality f) (section A a)
  simp only [Functor.comp_map, Functor.id_map, ConcreteCategory.comp_apply,
    section_skyscraper] at h
  simpa only [section_skyscraper] using h

private def germ (A : Cat) (a : A) : p.sheafFiber.obj (sky A) :=
  p.toPresheafFiber T tp (sky A).obj (E.hom.app (sky A) (section A a))
private abbrev counit (A : Cat) := p.skyscraperSheafAdjunction.counit.app A

private lemma counit_germ (A : Cat) :
    p.toPresheafFiber T tp (sky A).obj ≫ counit A = Pi.π (fun _ : p.fiber.obj T => A) tp := by
  have h := p.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 (sky A))
  change (p.skyscraperSheafAdjunction.homEquiv (sky A) A).symm (𝟙 (sky A)) =
    p.skyscraperPresheafHomEquiv.symm (𝟙 ((sky A).obj)) at h
  have hc : counit A = p.skyscraperPresheafHomEquiv.symm (𝟙 ((sky A).obj)) :=
    (p.skyscraperSheafAdjunction.homEquiv_symm_id A).symm.trans h
  rw [hc]
  simpa only [NatTrans.id_app, Category.id_comp] using
    p.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 ((sky A).obj)) T tp

private lemma germ_value (A : Cat) (a : A) : counit A (germ A a) = a :=
  (ConcreteCategory.congr_hom (counit_germ A) (E.hom.app (sky A) (section A a))).trans
    (section_coordinate A a)

private abbrev K (F : Sh) := smallEtaleGodementSectionsComplex.{0,1} X F
private def h0Class (A : Cat) (a : A) : (K (sky A)).homology 0 :=
  smallEtaleGodementGlobalSectionClassMap.{0,1} X (sky A) (section A a)
private abbrev h0Iso (F : Sh) := smallEtaleGodementGlobalSectionsH0Iso.{0,1} X F

private lemma decode_class (A : Cat) (a : A) :
    (h0Iso (sky A)).inv (h0Class A a) = section A a := by
  have h := ConcreteCategory.congr_hom ((h0Iso (sky A)).hom_inv_id) (section A a)
  change (h0Iso (sky A)).inv (h0Class A a) = section A a at h
  exact h

private lemma class_ne_zero (A : Cat) (a : A) (ha : a ≠ 0) : h0Class A a ≠ 0 := by
  intro h
  have hs := decode_class A a
  rw [h, map_zero] at hs
  have hv := section_coordinate A a
  rw [← hs, map_zero, map_zero] at hv
  exact ha hv.symm

private def scale (A : Cat) (n : ℤ) : A ⟶ A := AddCommGrpCat.ofHom
  { toFun := fun a => n • a
    map_zero' := smul_zero n
    map_add' := fun a b => smul_add n a b }

private lemma class_coefficient (A : Cat) (n : ℤ) (a : A) :
    HomologicalComplex.homologyMap
      (smallEtaleGodementSectionsMap.{0,1} X (p.skyscraperSheafFunctor.map (scale A n))) 0
      (h0Class A a) = h0Class A (n • a) := by
  have h := ConcreteCategory.congr_hom
    (smallEtaleGodementGlobalSectionClassMap_naturality.{0,1} X
      (p.skyscraperSheafFunctor.map (scale A n))) (section A a)
  simp only [ConcreteCategory.comp_apply] at h
  rw [section_naturality] at h
  exact h.symm

private abbrev FT := smallEtaleTensorSheaf.{0,1} X (sky I) (sky M)
private abbrev tensorStalk := smallEtalePointTensorSheafStalkIso.{0,1} X p (sky I) (sky M)
private def tensorCoefficient (s : Γ.obj FT) : I ⊗[ℤ] M :=
  TensorProduct.map (counit I).hom.toIntLinearMap (counit M).hom.toIntLinearMap
    (tensorStalk.hom (p.toPresheafFiber T tp FT.obj (E.hom.app FT s)))

private lemma tensor_section (a : I) (b : M) :
    tensorCoefficient (smallEtaleGammaTensorMap.{0,1} X (sky I) (sky M)
      ((section I a) ⊗ₜ[ℤ] (section M b))) = a ⊗ₜ[ℤ] b := by
  have h := smallEtaleGammaTensorMap_tmul.{0,1} X (sky I) (sky M)
    (section I a) (section M b)
  change E.hom.app FT (smallEtaleGammaTensorMap.{0,1} X (sky I) (sky M)
      ((section I a) ⊗ₜ[ℤ] (section M b))) =
    smallEtaleTensorSheafSectionMap.{0,1} X (sky I) (sky M) (op T)
      ((E.hom.app (sky I) (section I a)) ⊗ₜ[ℤ]
        (E.hom.app (sky M) (section M b))) at h
  unfold tensorCoefficient
  rw [h, smallEtalePointTensorSheafStalkIso_section_tmul, TensorProduct.map_tmul]
  change counit I (germ I a) ⊗ₜ[ℤ] counit M (germ M b) = _
  rw [germ_value, germ_value]

private def scalarTensor : I ⊗[ℤ] M →ₗ[ℤ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun a : I => fun b : M => a.down • b)
    (fun a b c => add_smul a.down b.down c)
    (fun n a b => by
      simpa only [ULift.down_smul, smul_eq_mul] using (smul_smul n a.down b).symm)
    (fun a b c => smul_add a.down b c)
    (fun n a b => smul_comm a.down n b))

private lemma scalarTensor_tmul (a : I) (b : M) :
    scalarTensor (a ⊗ₜ[ℤ] b) = a.down • b := TensorProduct.lift_tmul _ _ _

private abbrev cup := smallEtaleGodementHomologyCup.{0,1} X (sky I) (sky M) 0 0
private def cupClass (a : I) (b : M) : (K FT).homology 0 :=
  cup ((h0Class I a) ⊗ₜ[ℤ] (h0Class M b))
private def readClass (c : (K FT).homology 0) : M :=
  scalarTensor (tensorCoefficient ((h0Iso FT).inv c))
private def readCup (a : I) (b : M) : M := readClass (cupClass a b)

private lemma readCup_value (a : I) (b : M) : readCup a b = a.down • b := by
  have h := ConcreteCategory.congr_hom
    (smallEtaleGodementGlobalSectionsH0Iso_cup.{0,1} X (sky I) (sky M))
      ((section I a) ⊗ₜ[ℤ] (section M b))
  simp only [ConcreteCategory.comp_apply, AddCommGrpCat.tensorHom_apply] at h
  change (h0Iso FT).inv (cupClass a b) =
    smallEtaleGammaTensorMap.{0,1} X (sky I) (sky M)
      ((section I a) ⊗ₜ[ℤ] (section M b)) at h
  unfold readCup readClass
  rw [h, tensor_section, scalarTensor_tmul]

private lemma readClass_zero : readClass 0 = 0 := by
  simp only [readClass, tensorCoefficient, map_zero]

private abbrev oneZ : I := ULift.up (1 : ℤ)
private abbrev three : M := ULift.up (3 : ZMod 4)

-- The independently formed torsion global section gives a nonzero actual H0 class.
example : h0Class M three ≠ 0 := by
  apply class_ne_zero
  intro h
  have hd := congrArg ULift.down h
  norm_num at hd

-- The H0 decoder returns the original terminal coefficient value.
example : Pi.π (fun _ : p.fiber.obj T => M) tp
    (E.hom.app (sky M) ((h0Iso (sky M)).inv (h0Class M three))) = three := by
  rw [decode_class, section_coordinate]

-- Actual sheaf coefficient doubling acts on the constructed class before decoding.
example : Pi.π (fun _ : p.fiber.obj T => I) tp
    (E.hom.app (sky I) ((h0Iso (sky I)).inv
      (HomologicalComplex.homologyMap
        (smallEtaleGodementSectionsMap.{0,1} X (p.skyscraperSheafFunctor.map (scale I 2))) 0
        (h0Class I oneZ)))) = ULift.up (2 : ℤ) := by
  rw [class_coefficient, decode_class, section_coordinate]
  rfl

-- The tensor source has distinct ℤ and ℤ/4 coefficient carriers.
example : (readCup oneZ three).down = (3 : ZMod 4) := by
  rw [readCup_value]
  norm_num [oneZ, three]

example : (readCup (-oneZ) three).down = (1 : ZMod 4) := by
  rw [readCup_value]
  norm_num [oneZ, three, ULift.down_smul, smul_eq_mul, zsmul_eq_mul]

-- The source and target coefficient actions have different scalars.
example : (readClass (cup
    ((HomologicalComplex.homologyMap
      (smallEtaleGodementSectionsMap.{0,1} X (p.skyscraperSheafFunctor.map (scale I 2))) 0
      (h0Class I oneZ)) ⊗ₜ[ℤ]
     (HomologicalComplex.homologyMap
      (smallEtaleGodementSectionsMap.{0,1} X (p.skyscraperSheafFunctor.map (scale M 3))) 0
      (h0Class M three))))).down = (2 : ZMod 4) := by
  rw [class_coefficient, class_coefficient]
  change (readCup ((2 : ℤ) • oneZ) ((3 : ℤ) • three)).down = _
  rw [readCup_value]
  norm_num [oneZ, three, ULift.down_smul, smul_eq_mul, zsmul_eq_mul]

example : cupClass oneZ three ≠ 0 := by
  intro h
  have hv := readCup_value oneZ three
  change readClass (cupClass oneZ three) = _ at hv
  rw [h, readClass_zero] at hv
  have hd := congrArg ULift.down hv
  norm_num [oneZ, three] at hd

-- Four kills the torsion class, while its nonzero value was proved above.
example : (4 : ℤ) • h0Class M three = 0 := by
  have hs : (4 : ℤ) • three = 0 := by
    apply ULift.ext
    norm_num [three, ULift.down_smul, smul_eq_mul, zsmul_eq_mul]
  -- Linearity of the actual class map gives the same four-fold sum.
  change (4 : ℤ) •
    (smallEtaleGodementGlobalSectionClassMap.{0,1} X (sky M) (section M three)) = 0
  rw [← map_zsmul]
  have hsection : (4 : ℤ) • section M three = 0 := by
    apply (eSky M).addCommGroupIsoToAddEquiv.injective
    simp only [map_zsmul, section_skyscraper, map_zero, hs]
  rw [hsection, map_zero]

end MathlibExtTest.SmallEtaleGodementGlobalSectionsPairing
