/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGodementCupProduct
public import MathlibExt.AlgebraicGeometry.Sites.CanonicalPointTensorJoin
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.Analysis.Complex.Polynomial.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Noncommuting matrix coefficients in actual Godement H0 cups

The scheme is Spec ℝ, while the coefficient group is the world-one lift of Mat₂(ZMod 4).
Actual terminal coefficient maps give skyscraper sections before Godement coaugmentation,
cycle formation and homology projection. Matrix multiplication detects factor order:
E01 times E10 has coordinate00 equal to1, while the reversed product has coordinate00 zero.
Negating the first factor gives3 rather than1, and coefficient doubling gives the nonzero2.

Field tensor and canonical-point comparisons are evaluated on actual tensor-sheaf germs.
No comparison inverse selects an input class, and no acyclicity or quasi-isomorphism is
supplied. The native H0 cycle-projection inverse is used only as a decoder of a formed class.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite AlgebraicTopology
open AlgebraicGeometry.Scheme.DerivedSections
open scoped TensorProduct BigOperators Simplicial

namespace MathlibExtTest.SmallEtaleGodementCupFieldTensor

private abbrev Y := Spec (CommRingCat.of ℝ)
private def y₀ : Y := ⟨⊥, inferInstance⟩
private abbrev Ω := SeparableClosure (Y.residueField y₀)
private abbrev geometric := smallEtaleCanonicalGeometricMorphism Y y₀
private abbrev p := smallEtaleGeometricPointCommon.{0,1} geometric
private abbrev Cat := AddCommGrpCat.{1}
private abbrev B := Matrix (Fin 2) (Fin 2) (ZMod 4)
private abbrev V := ULift.{1} B
private abbrev M : Cat := AddCommGrpCat.of V
private abbrev I : Cat := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev F := p.skyscraperSheafFunctor.obj M
private abbrev FT := smallEtaleTensorSheaf.{0,1} Y F F
private abbrev Γ := Sheaf.Γ Y.smallEtaleTopology Cat
private abbrev E := smallEtaleGlobalTerminalIso.{0,1} Y
private abbrev T := Scheme.Etale.mk (𝟙 Y)
private instance : Unique (p.fiber.obj T) := p.uniqueFiberObj T (identityEtaleIsTerminal Y)
private abbrev tp : p.fiber.obj T := default

private abbrev e01 : V := ULift.up (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4))
private abbrev e10 : V := ULift.up (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ZMod 4))

private def multiplication : V ⊗[ℤ] V →ₗ[ℤ] V :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun a b : V => a * b)
    (fun a b c => add_mul a b c)
    (fun n a b => smul_mul_assoc n a b)
    (fun a b c => mul_add a b c)
    (fun n a b => by simpa only [smul_eq_mul] using smul_comm a n b))

private lemma multiplication_tmul (a b : V) : multiplication (a ⊗ₜ[ℤ] b) = a * b :=
  TensorProduct.lift_tmul _ _ _

private def integerSpan (v : V) : I ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun n => n.down • v
    map_zero' := zero_smul ℤ v
    map_add' := fun n m => add_smul n.down m.down v }

private def terminalCoefficient (v : V) : I ⟶ F.obj.obj (op T) :=
  Pi.lift (fun _ : p.fiber.obj T => integerSpan v)

private def integralMap (v : V) : integralSheaf.{0,1} Y ⟶ F :=
  ((constantSheafAdj Y.smallEtaleTopology Cat (identityEtaleIsTerminal Y)).homEquiv I F).symm
    (terminalCoefficient v)

private def coefficientSection (v : V) : Γ.obj F :=
  integralHomSections.{0,1} Y F (integralMap v)

private lemma section_coordinate (v : V) :
    Pi.π (fun _ : p.fiber.obj T => M) tp (E.hom.app F (coefficientSection v)) = v := by
  have hs := ConcreteCategory.congr_hom (E.inv_hom_id_app F)
    (integralHomTerminal.{0,1} Y F (integralMap v))
  change E.hom.app F (coefficientSection v) =
    integralHomTerminal.{0,1} Y F (integralMap v) at hs
  rw [hs]
  dsimp only [integralHomTerminal, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  change Pi.π (fun _ : p.fiber.obj T => M) tp
    (((constantSheafAdj Y.smallEtaleTopology Cat (identityEtaleIsTerminal Y)).homEquiv I F)
      (((constantSheafAdj Y.smallEtaleTopology Cat (identityEtaleIsTerminal Y)).homEquiv
        I F).symm (terminalCoefficient v)) (ULift.up (1 : ℤ))) = v
  rw [Equiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun _ : p.fiber.obj T => integerSpan v) tp) (ULift.up (1 : ℤ))
  change Pi.π (fun _ : p.fiber.obj T => M) tp
    (terminalCoefficient v (ULift.up (1 : ℤ))) = (1 : ℤ) • v at h
  simpa only [one_smul] using h

private def germ (v : V) : p.sheafFiber.obj F :=
  p.toPresheafFiber T tp F.obj (E.hom.app F (coefficientSection v))
private abbrev counit : p.sheafFiber.obj F ⟶ M := p.skyscraperSheafAdjunction.counit.app M

private lemma counit_germ :
    p.toPresheafFiber T tp F.obj ≫ counit = Pi.π (fun _ : p.fiber.obj T => M) tp := by
  have h := p.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 F)
  change (p.skyscraperSheafAdjunction.homEquiv F M).symm (𝟙 F) =
    p.skyscraperPresheafHomEquiv.symm (𝟙 F.obj) at h
  have hc : counit = p.skyscraperPresheafHomEquiv.symm (𝟙 F.obj) :=
    (p.skyscraperSheafAdjunction.homEquiv_symm_id M).symm.trans h
  rw [hc]
  simpa only [NatTrans.id_app, Category.id_comp] using
    p.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 F.obj) T tp

private lemma germ_value (v : V) : counit (germ v) = v :=
  (ConcreteCategory.congr_hom counit_germ (E.hom.app F (coefficientSection v))).trans
    (section_coordinate v)

private abbrev Sh := Sheaf Y.smallEtaleTopology Cat
private abbrev K (Q : Sh) := smallEtaleGodementSectionsComplex.{0,1} Y Q
private abbrev L := smallEtaleGodementStalks.{0,1} Y
private abbrev η (Q : Sh) := (smallEtaleGodementUnit.{0,1} Y).app Q
private abbrev eSections (Q : Sh) := smallEtaleGodementSectionsComponent.{0,1} Y (L.obj Q)

private def unitCochain (Q : Sh) (s : Γ.obj Q) : (K Q).X 0 := Γ.map (η Q) s
private abbrev coordinate (Q : Sh) : (K Q).X 0 ⟶ p.sheafFiber.obj Q :=
  (eSections Q).hom ≫ Pi.π (L.obj Q) y₀

private lemma unit_coordinate (Q : Sh) (s : Γ.obj Q) :
    coordinate Q (unitCochain Q s) = p.toPresheafFiber T tp Q.obj (E.hom.app Q s) := by
  let u := p.skyscraperSheafAdjunction.unit.app Q
  let π := Pi.π (fun _ : p.fiber.obj T => p.sheafFiber.obj Q) tp
  let eSky := smallEtaleSkyscraperSectionsIso.{0,1} geometric
  let πQ := Pi.π (fun y : Y => (smallEtaleGeometricPointCommon.{0,1}
    (smallEtaleCanonicalGeometricMorphism Y y)).skyscraperSheafFunctor.obj (L.obj Q y)) y₀
  have hE := E.hom.naturality u
  have h : Γ.map (η Q) ≫ coordinate Q = E.hom.app Q ≫ p.toPresheafFiber T tp Q.obj := by
    calc
      _ = Γ.map (η Q) ≫ (Γ.map πQ ≫ eSky.hom.app (p.sheafFiber.obj Q)) := by
        rw [smallEtaleGodementSectionsComponent_projection]
      _ = Γ.map ((η Q) ≫ πQ) ≫ eSky.hom.app (p.sheafFiber.obj Q) := by
        rw [Γ.map_comp]
        simp only [Category.assoc]
      _ = Γ.map u ≫ eSky.hom.app (p.sheafFiber.obj Q) := by
        rw [smallEtaleGodementUnit_projection]
      _ = Γ.map u ≫ E.hom.app (p.skyscraperSheafFunctor.obj (p.sheafFiber.obj Q)) ≫ π := by
        rw [smallEtaleSkyscraperSectionsIso_hom geometric (p.sheafFiber.obj Q) tp]
        simp only [Category.assoc]
      _ = E.hom.app Q ≫ u.hom.app (op T) ≫ π := by
        simpa only [Category.assoc] using congrArg (fun f => f ≫ π) hE
      _ = _ := by rw [p.skyscraperSheafAdjunction_unit_app_π Q T tp]
  exact ConcreteCategory.congr_hom h s

private lemma unit_closed (Q : Sh) (s : Γ.obj Q) :
    ((K Q).sc 0).g (unitCochain Q s) = 0 := by
  have h := congrArg Γ.map (smallEtaleGodementUnit_d_zero.{0,1} Y Q)
  rw [Functor.map_comp, Functor.map_zero] at h
  change Γ.map (η Q) ≫ (K Q).d 0 1 = 0 at h
  change ((K Q).d 0 ((ComplexShape.up ℕ).next 0)).hom (unitCochain Q s) = 0
  rw [(ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 0 1 rfl)]
  exact ConcreteCategory.congr_hom h s

private def cycle (Q : Sh) (s : Γ.obj Q) : (K Q).cycles 0 :=
  ((K Q).sc 0).cyclesMk (unitCochain Q s) (unit_closed Q s)
private def homologyClass (Q : Sh) (s : Γ.obj Q) : (K Q).homology 0 :=
  (K Q).homologyπ 0 (cycle Q s)
private abbrev read₀ (Q : Sh) : (K Q).homology 0 ⟶ (K Q).X 0 :=
  (K Q).isoHomologyπ₀.inv ≫ (K Q).iCycles 0

private lemma read_projection (Q : Sh) (z : (K Q).cycles 0) :
    read₀ Q ((K Q).homologyπ 0 z) = (K Q).iCycles 0 z := by
  have h := ConcreteCategory.congr_hom (K Q).isoHomologyπ₀.hom_inv_id z
  change (K Q).isoHomologyπ₀.inv ((K Q).homologyπ 0 z) = z at h
  exact congrArg ((K Q).iCycles 0).hom h

private lemma read_class (Q : Sh) (s : Γ.obj Q) :
    read₀ Q (homologyClass Q s) = unitCochain Q s :=
  (read_projection Q (cycle Q s)).trans
    (ShortComplex.i_cyclesMk ((K Q).sc 0) (unitCochain Q s) (unit_closed Q s))

private def tensorSection (a b : Γ.obj F) : Γ.obj FT :=
  smallEtaleGammaTensorMap.{0,1} Y F F (a ⊗ₜ[ℤ] b)
private abbrev tensorStalk := smallEtalePointTensorSheafStalkIso.{0,1} Y p F F
private def tensorCoordinate (c : (K FT).X 0) : V ⊗[ℤ] V :=
  TensorProduct.map counit.hom.toIntLinearMap counit.hom.toIntLinearMap
    (tensorStalk.hom (coordinate FT c))

private lemma tensor_coordinate_unit (a b : V) :
    tensorCoordinate (unitCochain FT
      (tensorSection (coefficientSection a) (coefficientSection b))) = a ⊗ₜ[ℤ] b := by
  have hs := smallEtaleGammaTensorMap_tmul.{0,1} Y F F
    (coefficientSection a) (coefficientSection b)
  change E.hom.app FT (tensorSection (coefficientSection a) (coefficientSection b)) =
    smallEtaleTensorSheafSectionMap.{0,1} Y F F (op T)
      ((E.hom.app F (coefficientSection a)) ⊗ₜ[ℤ]
        (E.hom.app F (coefficientSection b))) at hs
  unfold tensorCoordinate
  rw [unit_coordinate, hs, smallEtalePointTensorSheafStalkIso_section_tmul,
    TensorProduct.map_tmul]
  change counit (germ a) ⊗ₜ[ℤ] counit (germ b) = _
  rw [germ_value, germ_value]

private lemma pairing_zero :
    smallEtaleGodementCoresolutionTensorPairing.{0,1} Y F F 0 =
      smallEtaleGodementTensorPairing.{0,1} Y F F := by
  let G := smallEtaleGodementMonad.{0,1} Y
  have h (Q : Sh) : Monad.coresolutionObjIso G Q 0 = Iso.refl (G.obj Q) := by
    apply Iso.ext
    rw [Monad.coresolutionObjIso_hom]
    rfl
  simp only [smallEtaleGodementCoresolutionTensorPairing, h, Iso.refl_hom, Iso.refl_inv,
    smallEtaleTensorSheafMap_id, smallEtaleGodementPowerTensorPairing,
    Category.id_comp, Category.comp_id]

private lemma cup_unit (a b : Γ.obj F) :
    smallEtaleGodementCochainCup.{0,1} Y F F 0 0
      ((unitCochain F a) ⊗ₜ[ℤ] (unitCochain F b)) =
      unitCochain FT (tensorSection a b) := by
  have hf : AlexanderWhitney.frontInclusion 0 0 0 rfl = 𝟙 (SimplexCategory.mk 0) :=
    SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim _ _)
  have hb : AlexanderWhitney.backInclusion 0 0 0 rfl = 𝟙 (SimplexCategory.mk 0) :=
    SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim _ _)
  have hc : smallEtaleGodementCochainCup.{0,1} Y F F 0 0 =
      smallEtaleGammaTensorMap.{0,1} Y
        ((smallEtaleGodement.{0,1} Y).obj F) ((smallEtaleGodement.{0,1} Y).obj F) ≫
          Γ.map (smallEtaleGodementTensorPairing.{0,1} Y F F) := by
    dsimp only [smallEtaleGodementCochainCup]
    rw [hf, hb]
    simp only [Functor.map_id]
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ _ = _
    simpa only [tensorHom_id, id_whiskerRight, Category.id_comp, pairing_zero]
  have hn := smallEtaleGammaTensorMap_naturality.{0,1} Y (η F) (η F)
  have hu := congrArg Γ.map (smallEtaleGodementTensorPairing_unit.{0,1} Y F F)
  rw [Functor.map_comp] at hu
  have h : AddCommGrpCat.ofHom (TensorProduct.map
      (Γ.map (η F)).hom.toIntLinearMap (Γ.map (η F)).hom.toIntLinearMap).toAddMonoidHom ≫
        smallEtaleGodementCochainCup.{0,1} Y F F 0 0 =
      smallEtaleGammaTensorMap.{0,1} Y F F ≫ Γ.map (η FT) := by
    rw [hc, ← Category.assoc, hn, Category.assoc, hu]
  have hv := ConcreteCategory.congr_hom h (a ⊗ₜ[ℤ] b)
  simpa only [ConcreteCategory.comp_apply, TensorProduct.map_tmul] using hv

private abbrev cup₀ := smallEtaleGodementHomologyCup.{0,1} Y F F 0 0
private def cupClass (a b : V) : (K FT).homology 0 :=
  cup₀ ((homologyClass F (coefficientSection a)) ⊗ₜ[ℤ]
    (homologyClass F (coefficientSection b)))

private lemma read_cup (a b : V) :
    read₀ FT (cupClass a b) =
      unitCochain FT (tensorSection (coefficientSection a) (coefficientSection b)) := by
  let x := cycle F (coefficientSection a)
  let y := cycle F (coefficientSection b)
  let P := smallEtaleGodementGradedPairing.{0,1} Y F F
  have h := ConcreteCategory.congr_hom
    (smallEtaleGodementHomologyCup_pi.{0,1} Y F F 0 0) (x ⊗ₜ[ℤ] y)
  have ht : ((K F).homologyπ 0 ⊗ₘ (K F).homologyπ 0) (x ⊗ₜ[ℤ] y) =
      (homologyClass F (coefficientSection a)) ⊗ₜ[ℤ]
        (homologyClass F (coefficientSection b)) := by
    change TensorProduct.map ((K F).homologyπ 0).hom.toIntLinearMap
      ((K F).homologyπ 0).hom.toIntLinearMap (x ⊗ₜ[ℤ] y) = _
    exact TensorProduct.map_tmul _ _ _ _
  simp only [ConcreteCategory.comp_apply] at h
  rw [ht] at h
  have hi := ConcreteCategory.congr_hom (P.pairCycles_i 0 0) (x ⊗ₜ[ℤ] y)
  have hix : (K F).iCycles 0 x = unitCochain F (coefficientSection a) :=
    ShortComplex.i_cyclesMk ((K F).sc 0) _ _
  have hiy : (K F).iCycles 0 y = unitCochain F (coefficientSection b) :=
    ShortComplex.i_cyclesMk ((K F).sc 0) _ _
  have hti : ((K F).iCycles 0 ⊗ₘ (K F).iCycles 0) (x ⊗ₜ[ℤ] y) =
      (unitCochain F (coefficientSection a)) ⊗ₜ[ℤ]
        (unitCochain F (coefficientSection b)) := by
    change TensorProduct.map ((K F).iCycles 0).hom.toIntLinearMap
      ((K F).iCycles 0).hom.toIntLinearMap (x ⊗ₜ[ℤ] y) = _
    rw [TensorProduct.map_tmul, hix, hiy]
  simp only [ConcreteCategory.comp_apply] at hi
  rw [hti, smallEtaleGodementGradedPairing_pair] at hi
  exact (congrArg (read₀ FT).hom h).trans
    ((read_projection FT (P.pairCycles 0 0 (x ⊗ₜ[ℤ] y))).trans
      (hi.trans (cup_unit (coefficientSection a) (coefficientSection b))))

private def cupValue (a b : V) : V :=
  multiplication (tensorCoordinate (read₀ FT (cupClass a b)))
private lemma cup_value (a b : V) : cupValue a b = a * b := by
  unfold cupValue
  rw [read_cup, tensor_coordinate_unit, multiplication_tmul]

example : (cupValue e01 e10).down 0 0 = (1 : ZMod 4) := by
  rw [cup_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (cupValue e10 e01).down 0 0 = (0 : ZMod 4) := by
  rw [cup_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (cupValue (-e01) e10).down 0 0 = (3 : ZMod 4) := by
  rw [cup_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (cupValue ((2 : ℤ) • e01) e10).down 0 0 = (2 : ZMod 4) := by
  rw [cup_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : cupClass e01 e10 ≠ 0 := by
  intro h
  have hc : cupValue e01 e10 = 0 := by
    unfold cupValue tensorCoordinate
    rw [h]
    change multiplication (TensorProduct.map counit.hom.toIntLinearMap
      counit.hom.toIntLinearMap
        (tensorStalk.hom.hom ((coordinate FT).hom ((read₀ FT).hom 0)))) = 0
    simp only [map_zero]
  have hv := congrArg (fun a : V => a.down 0 0) hc
  rw [cup_value] at hv
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two] at hv

private instance : IsSepClosure ℝ ℂ := by infer_instance
attribute [local instance] IsSepClosure.sep_closed
private abbrev q := smallEtaleGeometricPointCommon.{0,1} (Spec.algebraMap ℝ ℂ)
private abbrev q₀ := fieldGeometricPoint ℝ ℂ
private instance : Unique (q₀.fiber.obj T) := q₀.uniqueFiberObj T (identityEtaleIsTerminal Y)
private abbrev tq : q.fiber.obj T := ULift.up (default : q₀.fiber.obj T)
private abbrev pointComparison := fieldCanonicalCommonPointIso.{0,1} ℝ ℂ y₀
private abbrev stalkComparison := fieldCanonicalCommonStalkIso.{0,1} ℝ ℂ y₀
private abbrev fieldTensor := smallEtalePointTensorSheafStalkIso.{0,1} Y q F F
private abbrev fieldRepTensor := fieldPointTensorTopRepIso.{0,1} ℝ ℂ F F

private def fieldGerm (v : V) : q.sheafFiber.obj F :=
  q.toPresheafFiber T tq F.obj (E.hom.app F (coefficientSection v))
private def fieldTensorGerm (a b : V) : q.sheafFiber.obj FT :=
  q.toPresheafFiber T tq FT.obj (smallEtaleTensorSheafSectionMap.{0,1} Y F F (op T)
    ((E.hom.app F (coefficientSection a)) ⊗ₜ[ℤ]
      (E.hom.app F (coefficientSection b))))
private def canonicalTensorGerm (a b : V) : p.sheafFiber.obj FT :=
  p.toPresheafFiber T tp FT.obj (smallEtaleTensorSheafSectionMap.{0,1} Y F F (op T)
    ((E.hom.app F (coefficientSection a)) ⊗ₜ[ℤ]
      (E.hom.app F (coefficientSection b))))

private lemma compare_germ (v : V) : stalkComparison.hom.app F (fieldGerm v) = germ v := by
  have h := pointHom_presheafFiber_germ.{0,1} Y pointComparison.hom F.obj T tq
  change q.toPresheafFiber T tq F.obj ≫ stalkComparison.hom.app F =
    p.toPresheafFiber T (pointComparison.hom.hom.app T tq) F.obj at h
  have hz : pointComparison.hom.hom.app T tq = tp := Subsingleton.elim _ _
  rw [hz] at h
  exact ConcreteCategory.congr_hom h (E.hom.app F (coefficientSection v))

private abbrev fieldCoefficient : q.sheafFiber.obj F ⟶ M :=
  stalkComparison.hom.app F ≫ counit
private lemma field_coefficient_germ (v : V) : fieldCoefficient (fieldGerm v) = v :=
  (congrArg counit (compare_germ v)).trans (germ_value v)

private lemma field_tensor_germ (a b : V) :
    fieldTensor.hom (fieldTensorGerm a b) = fieldGerm a ⊗ₜ[ℤ] fieldGerm b := by
  have h := fieldPointTensorTopRepIso_original_germ_tmul.{0,1} ℝ ℂ F F T
    (default : q₀.fiber.obj T)
    (E.hom.app F (coefficientSection a)) (E.hom.app F (coefficientSection b))
  change fieldRepTensor.hom.hom (fieldTensorGerm a b) = fieldGerm a ⊗ₜ[ℤ] fieldGerm b at h
  simpa only [fieldPointTensorTopRepIso_hom_apply] using h

private def fieldValue (a b : V) : V :=
  multiplication (TensorProduct.map fieldCoefficient.hom.toIntLinearMap
    fieldCoefficient.hom.toIntLinearMap (fieldRepTensor.hom.hom (fieldTensorGerm a b)))
private lemma field_value (a b : V) : fieldValue a b = a * b := by
  unfold fieldValue
  rw [fieldPointTensorTopRepIso_hom_apply, field_tensor_germ, TensorProduct.map_tmul,
    field_coefficient_germ, field_coefficient_germ, multiplication_tmul]

private def canonicalValue (a b : V) : V :=
  multiplication (TensorProduct.map counit.hom.toIntLinearMap counit.hom.toIntLinearMap
    (tensorStalk.hom (stalkComparison.hom.app FT (fieldTensorGerm a b))))
private lemma canonical_value (a b : V) : canonicalValue a b = a * b := by
  have h := ConcreteCategory.congr_hom
    (fieldCanonicalCommonStalkIso_tensor.{0,1} ℝ ℂ y₀ F F) (fieldTensorGerm a b)
  change tensorStalk.hom (stalkComparison.hom.app FT (fieldTensorGerm a b)) =
    TensorProduct.map (stalkComparison.hom.app F).hom.toIntLinearMap
      (stalkComparison.hom.app F).hom.toIntLinearMap
        (fieldTensor.hom (fieldTensorGerm a b)) at h
  unfold canonicalValue
  rw [h, field_tensor_germ, TensorProduct.map_tmul, TensorProduct.map_tmul,
    compare_germ, compare_germ, germ_value, germ_value, multiplication_tmul]

private def inverseCanonicalValue (a b : V) : V :=
  multiplication (TensorProduct.map fieldCoefficient.hom.toIntLinearMap
    fieldCoefficient.hom.toIntLinearMap
      (fieldTensor.hom (stalkComparison.inv.app FT (canonicalTensorGerm a b))))
private lemma inverse_canonical_value (a b : V) : inverseCanonicalValue a b = a * b := by
  have h := ConcreteCategory.congr_hom
    (fieldCanonicalCommonStalkIso_inv_tensor.{0,1} ℝ ℂ y₀ F F) (canonicalTensorGerm a b)
  change fieldTensor.hom (stalkComparison.inv.app FT (canonicalTensorGerm a b)) =
    TensorProduct.map (stalkComparison.inv.app F).hom.toIntLinearMap
      (stalkComparison.inv.app F).hom.toIntLinearMap
        (tensorStalk.hom (canonicalTensorGerm a b)) at h
  have hg : tensorStalk.hom (canonicalTensorGerm a b) = germ a ⊗ₜ[ℤ] germ b :=
    smallEtalePointTensorSheafStalkIso_section_tmul.{0,1} Y p F F T tp _ _
  have hi (v : V) : fieldCoefficient (stalkComparison.inv.app F (germ v)) = v := by
    have hv := ConcreteCategory.congr_hom (stalkComparison.inv_hom_id_app F) (germ v)
    change stalkComparison.hom.app F (stalkComparison.inv.app F (germ v)) = germ v at hv
    exact (congrArg counit hv).trans (germ_value v)
  unfold inverseCanonicalValue
  rw [h, hg, TensorProduct.map_tmul, TensorProduct.map_tmul, hi, hi, multiplication_tmul]

private def scaleTwo : M ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun v => (2 : ℤ) • v
    map_zero' := smul_zero _
    map_add' := fun a b => smul_add _ a b }
private abbrev coefficientMap := p.skyscraperSheafFunctor.map scaleTwo
private abbrev tensorCoefficientMap := smallEtaleTensorSheafMap.{0,1} Y coefficientMap (𝟙 F)
private lemma field_coefficient_naturality :
    q.sheafFiber.map coefficientMap ≫ fieldCoefficient = fieldCoefficient ≫ scaleTwo := by
  have hn := stalkComparison.hom.naturality coefficientMap
  have hc := p.skyscraperSheafAdjunction.counit.naturality scaleTwo
  change p.sheafFiber.map coefficientMap ≫ counit = counit ≫ scaleTwo at hc
  calc
    _ = (q.sheafFiber.map coefficientMap ≫ stalkComparison.hom.app F) ≫ counit := by
      simp only [fieldCoefficient, Category.assoc]
    _ = stalkComparison.hom.app F ≫ p.sheafFiber.map coefficientMap ≫ counit := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ counit) hn
    _ = fieldCoefficient ≫ scaleTwo := by
      simpa only [fieldCoefficient, Category.assoc] using
        congrArg (fun f => stalkComparison.hom.app F ≫ f) hc

private def mappedFieldValue (a b : V) : V :=
  multiplication (TensorProduct.map fieldCoefficient.hom.toIntLinearMap
    fieldCoefficient.hom.toIntLinearMap (fieldRepTensor.hom.hom
      (q.sheafFiber.map tensorCoefficientMap (fieldTensorGerm a b))))
private lemma mapped_field_value (a b : V) : mappedFieldValue a b = ((2 : ℤ) • a) * b := by
  have h := ConcreteCategory.congr_hom
    (smallEtalePointTensorSheafStalkIso_naturality.{0,1} Y q coefficientMap (𝟙 F))
    (fieldTensorGerm a b)
  change fieldTensor.hom (q.sheafFiber.map tensorCoefficientMap (fieldTensorGerm a b)) =
    TensorProduct.map (q.sheafFiber.map coefficientMap).hom.toIntLinearMap
      (q.sheafFiber.map (𝟙 F)).hom.toIntLinearMap
        (fieldTensor.hom (fieldTensorGerm a b)) at h
  have ha := ConcreteCategory.congr_hom field_coefficient_naturality (fieldGerm a)
  change fieldCoefficient (q.sheafFiber.map coefficientMap (fieldGerm a)) =
    scaleTwo (fieldCoefficient (fieldGerm a)) at ha
  unfold mappedFieldValue
  rw [fieldPointTensorTopRepIso_hom_apply, h, field_tensor_germ, TensorProduct.map_tmul,
    TensorProduct.map_tmul, ha, field_coefficient_germ]
  simpa only [Functor.map_id, ConcreteCategory.id_apply, field_coefficient_germ,
    multiplication_tmul, scaleTwo]

example : (fieldValue e01 e10).down 0 0 = (1 : ZMod 4) := by
  rw [field_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (canonicalValue e01 e10).down 0 0 = (1 : ZMod 4) := by
  rw [canonical_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (inverseCanonicalValue e01 e10).down 0 0 = (1 : ZMod 4) := by
  rw [inverse_canonical_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

example : (mappedFieldValue e01 e10).down 0 0 = (2 : ZMod 4) := by
  rw [mapped_field_value]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

end MathlibExtTest.SmallEtaleGodementCupFieldTensor
