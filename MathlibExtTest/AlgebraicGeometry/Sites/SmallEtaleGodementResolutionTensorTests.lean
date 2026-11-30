/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGodementTensorPairing
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Torsion matrix tensors in the Godement resolution

Use the canonical geometric point over the zero prime of `Spec ℝ`, with coefficients
`ULift.{1} (Matrix (Fin 2) (Fin 2) (ZMod 4))`. The matrices `E01` and `E10` have noncommuting
products. Integer multiplication followed by the `(0,0)` matrix entry detects their ordered
tensor by one and its reversal by zero. Applying coefficient scalars two and three gives
detector value two modulo four.

Native constant-sheaf adjunction maps first form the matrix sections. The sheafification unit
then forms their tensor section, and native germs form its stalk class before any comparison.
The actual augmented Godement maps provide the resolution inputs; no comparison inverse,
flatness, acyclicity or quasi-isomorphism certificate is supplied to the fixture.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicTopology
open AlgebraicGeometry.Scheme.DerivedSections
open scoped TensorProduct BigOperators

namespace SmallEtaleGodementResolutionTensorTests

private abbrev Y := Spec (CommRingCat.of ℝ)
private def y₀ : Y := ⟨⊥, inferInstance⟩
private abbrev Ω := SeparableClosure (Y.residueField y₀)
private abbrev f := smallEtaleCanonicalGeometricMorphism Y y₀
private abbrev p := smallEtaleGeometricPointCommon.{0, 1} f
private abbrev A := AddCommGrpCat.{1}
private abbrev V := Matrix (Fin 2) (Fin 2) (ZMod 4)
private abbrev M : A := AddCommGrpCat.of (ULift.{1} V)
private abbrev Z : A := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev Q := p.skyscraperSheafFunctor.obj M
private abbrev T := Scheme.Etale.mk (𝟙 Y)
private abbrev Γ := Sheaf.Γ Y.smallEtaleTopology A
private abbrev E := smallEtaleGlobalTerminalIso.{0, 1} Y

private def terminalPoint : p.fiber.obj T := by
  let _ : Unique (p.fiber.obj T) := p.uniqueFiberObj T (identityEtaleIsTerminal Y)
  exact default

private def matrixUnit (i j : Fin 2) : M :=
  ULift.up (fun r s => if r = i ∧ s = j then 1 else 0)

private abbrev e01 := matrixUnit 0 1
private abbrev e10 := matrixUnit 1 0

private lemma e01_nonzero : e01 ≠ 0 := by
  intro h
  have hh := congrArg (fun a : M => a.down 0 1) h
  norm_num [matrixUnit] at hh

private def down : M →ₗ[ℤ] V :=
  (ULift.moduleEquiv : ULift.{1} V ≃ₗ[ℤ] V).toLinearMap

private def entry00 : V →ₗ[ℤ] ZMod 4 :=
  (LinearMap.proj (0 : Fin 2)).comp (LinearMap.proj (0 : Fin 2))

private def detector : M ⊗[ℤ] M →ₗ[ℤ] ZMod 4 :=
  entry00.comp ((LinearMap.mul' ℤ V).comp (TensorProduct.map down down))

private lemma detector_tmul (a b : M) : detector (a ⊗ₜ[ℤ] b) = (a.down * b.down) 0 0 := rfl

private def coefficient (a : M) : Z ⟶ M :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ULift.{1} ℤ => n.down • a) (by
    intro n m
    change (n.down + m.down) • a = n.down • a + m.down • a
    exact add_zsmul a n.down m.down))

private def terminalCoefficient (a : M) : Z ⟶ Q.obj.obj (op T) :=
  Pi.lift (fun _ : p.fiber.obj T => coefficient a)

private def integralMap (a : M) : integralSheaf.{0, 1} Y ⟶ Q :=
  ((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv Z Q).symm
    (terminalCoefficient a)

private def sectionValue (a : M) : Γ.obj Q :=
  integralHomSections.{0, 1} Y Q (integralMap a)

private lemma section_terminal (a : M) :
    E.hom.app Q (sectionValue a) = terminalCoefficient a (ULift.up (1 : ℤ)) := by
  have h := ConcreteCategory.congr_hom (E.inv_hom_id_app Q)
    (integralHomTerminal.{0, 1} Y Q (integralMap a))
  change E.hom.app Q (E.inv.app Q (integralHomTerminal.{0, 1} Y Q (integralMap a))) =
    integralHomTerminal.{0, 1} Y Q (integralMap a) at h
  change E.hom.app Q (E.inv.app Q (integralHomTerminal.{0, 1} Y Q (integralMap a))) = _
  rw [h]
  dsimp only [integralHomTerminal, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  change ((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv Z Q)
    (((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv Z Q).symm
      (terminalCoefficient a)) (ULift.up (1 : ℤ)) = _
  rw [Equiv.apply_symm_apply]

private lemma section_coordinate (a : M) :
    Pi.π (fun _ : p.fiber.obj T => M) terminalPoint (E.hom.app Q (sectionValue a)) = a := by
  rw [section_terminal]
  have h := ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun _ : p.fiber.obj T => coefficient a) terminalPoint)
    (ULift.up (1 : ℤ))
  change Pi.π (fun _ : p.fiber.obj T => M) terminalPoint
    (terminalCoefficient a (ULift.up (1 : ℤ))) = (1 : ℤ) • a at h
  exact h.trans (one_zsmul a)

private def germ (a : M) : p.sheafFiber.obj Q :=
  p.toPresheafFiber T terminalPoint Q.obj (E.hom.app Q (sectionValue a))

private def counit : p.sheafFiber.obj Q ⟶ M :=
  p.skyscraperPresheafHomEquiv.symm (𝟙 Q.obj)

private lemma germ_value (a : M) : counit (germ a) = a := by
  have h := p.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 Q.obj) T terminalPoint
  simp only [NatTrans.id_app, Category.id_comp] at h
  have hh := ConcreteCategory.congr_hom h (E.hom.app Q (sectionValue a))
  simp only [ConcreteCategory.comp_apply] at hh
  exact hh.trans (section_coordinate a)

private abbrev QQ := smallEtaleTensorSheaf.{0, 1} Y Q Q
private abbrev τ := smallEtalePointTensorSheafStalkIso.{0, 1} Y p Q Q

private def tensorSection (a b : M) : QQ.obj.obj (op T) :=
  smallEtaleTensorSheafSectionMap.{0, 1} Y Q Q (op T)
    ((E.hom.app Q (sectionValue a)) ⊗ₜ[ℤ] (E.hom.app Q (sectionValue b)))

private def tensorGerm (a b : M) : p.sheafFiber.obj QQ :=
  p.toPresheafFiber T terminalPoint QQ.obj (tensorSection a b)

private def tensorDetector : p.sheafFiber.obj QQ →ₗ[ℤ] ZMod 4 :=
  detector.comp ((TensorProduct.map counit.hom.toIntLinearMap counit.hom.toIntLinearMap).comp
    τ.hom.hom.toIntLinearMap)

private lemma tensor_coordinate (a b : M) : τ.hom (tensorGerm a b) =
    (germ a) ⊗ₜ[ℤ] (germ b) :=
  smallEtalePointTensorSheafStalkIso_section_tmul.{0, 1} Y p Q Q T terminalPoint
    (E.hom.app Q (sectionValue a)) (E.hom.app Q (sectionValue b))

private lemma tensor_value (a b : M) : tensorDetector (tensorGerm a b) =
    (a.down * b.down) 0 0 := by
  change detector (TensorProduct.map counit.hom.toIntLinearMap counit.hom.toIntLinearMap
    (τ.hom (tensorGerm a b))) = _
  rw [tensor_coordinate, TensorProduct.map_tmul]
  change detector ((counit (germ a)) ⊗ₜ[ℤ] (counit (germ b))) = _
  rw [germ_value, germ_value, detector_tmul]

private def scale (n : ℤ) : M ⟶ M :=
  AddCommGrpCat.ofHom (n • AddMonoidHom.id (ULift.{1} V))

private abbrev scaleQ (n : ℤ) := p.skyscraperSheafFunctor.map (scale n)

private lemma counit_is_native : counit = p.skyscraperSheafAdjunction.counit.app M := by
  have h := p.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 Q)
  change (p.skyscraperSheafAdjunction.homEquiv Q M).symm (𝟙 Q) = counit at h
  exact h.symm.trans (p.skyscraperSheafAdjunction.homEquiv_symm_id M)

private lemma scaled_germ_value (n : ℤ) (a : M) :
    counit (p.sheafFiber.map (scaleQ n) (germ a)) = n • a := by
  have h := ConcreteCategory.congr_hom
    (p.skyscraperSheafAdjunction.counit.naturality (scale n)) (germ a)
  simp only [Functor.comp_map, Functor.id_map, ConcreteCategory.comp_apply] at h
  change (p.skyscraperSheafAdjunction.counit.app M)
    (p.sheafFiber.map (scaleQ n) (germ a)) =
      n • (p.skyscraperSheafAdjunction.counit.app M) (germ a) at h
  simpa only [← counit_is_native, germ_value] using h

private def mappedTensorGerm : p.sheafFiber.obj QQ :=
  p.sheafFiber.map (smallEtaleTensorSheafMap.{0, 1} Y (scaleQ 2) (scaleQ 3))
    (tensorGerm e01 e10)

private lemma mapped_tensor_value : tensorDetector mappedTensorGerm = (2 : ZMod 4) := by
  have h := ConcreteCategory.congr_hom
    (smallEtalePointTensorSheafStalkIso_naturality.{0, 1} Y p (scaleQ 2) (scaleQ 3))
    (tensorGerm e01 e10)
  simp only [ConcreteCategory.comp_apply] at h
  change τ.hom mappedTensorGerm =
    TensorProduct.map (p.sheafFiber.map (scaleQ 2)).hom.toIntLinearMap
      (p.sheafFiber.map (scaleQ 3)).hom.toIntLinearMap (τ.hom (tensorGerm e01 e10)) at h
  change detector (TensorProduct.map counit.hom.toIntLinearMap counit.hom.toIntLinearMap
    (τ.hom mappedTensorGerm)) = _
  rw [h, tensor_coordinate, TensorProduct.map_tmul, TensorProduct.map_tmul]
  change detector ((counit (p.sheafFiber.map (scaleQ 2) (germ e01))) ⊗ₜ[ℤ]
    (counit (p.sheafFiber.map (scaleQ 3) (germ e10)))) = _
  rw [scaled_germ_value, scaled_germ_value, detector_tmul]
  norm_num [matrixUnit, Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul]

private abbrev G := smallEtaleGodement.{0, 1} Y
private abbrev uQ := (smallEtaleGodementUnit.{0, 1} Y).app Q
private abbrev uQQ := (smallEtaleGodementUnit.{0, 1} Y).app QQ
private abbrev mQ := smallEtaleGodementTensorPairing.{0, 1} Y Q Q
private abbrev rQQ := smallEtaleGodementUnitStalkRetraction.{0, 1} Y QQ y₀

private def pairedUnitGerm : p.sheafFiber.obj (G.obj QQ) :=
  p.sheafFiber.map mQ
    (p.sheafFiber.map (smallEtaleTensorSheafMap.{0, 1} Y uQ uQ) (tensorGerm e01 e10))

private lemma paired_unit_retraction : rQQ pairedUnitGerm = tensorGerm e01 e10 := by
  have h := congrArg p.sheafFiber.map (smallEtaleGodementTensorPairing_unit.{0, 1} Y Q Q)
  rw [p.sheafFiber.map_comp] at h
  have hv := ConcreteCategory.congr_hom h (tensorGerm e01 e10)
  simp only [ConcreteCategory.comp_apply] at hv
  change pairedUnitGerm = p.sheafFiber.map uQQ (tensorGerm e01 e10) at hv
  have hr := ConcreteCategory.congr_hom
    (smallEtaleGodementUnitStalkRetraction_identity.{0, 1} Y QQ y₀) (tensorGerm e01 e10)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hr
  change rQQ (p.sheafFiber.map uQQ (tensorGerm e01 e10)) = tensorGerm e01 e10 at hr
  exact (congrArg rQQ hv).trans hr

/-- Ordered matrix multiplication detects a nonzero tensor germ. -/
example : tensorDetector (tensorGerm e01 e10) = (1 : ZMod 4) ∧ tensorGerm e01 e10 ≠ 0 := by
  have h := tensor_value e01 e10
  norm_num [matrixUnit, Matrix.mul_apply, Fin.sum_univ_two] at h
  refine ⟨h, ?_⟩
  intro hz
  rw [hz, map_zero] at h
  norm_num at h

/-- Reversing the two actual matrix factors changes the chosen coordinate to zero. -/
example : tensorDetector (tensorGerm e10 e01) = (0 : ZMod 4) := by
  have h := tensor_value e10 e01
  norm_num [matrixUnit, Matrix.mul_apply, Fin.sum_univ_two] at h
  exact h

/-- The two coefficient maps give the actual nonzero value six modulo four. -/
example : tensorDetector mappedTensorGerm = (2 : ZMod 4) ∧ mappedTensorGerm ≠ 0 := by
  refine ⟨mapped_tensor_value, ?_⟩
  intro h
  have hv := mapped_tensor_value
  rw [h, map_zero] at hv
  norm_num at hv

/-- The Godement tensor pairing of the two unit images retains the ordered tensor detector. -/
example : tensorDetector (rQQ pairedUnitGerm) = (1 : ZMod 4) ∧ pairedUnitGerm ≠ 0 := by
  have h := tensor_value e01 e10
  norm_num [matrixUnit, Matrix.mul_apply, Fin.sum_univ_two] at h
  refine ⟨by rw [paired_unit_retraction]; exact h, ?_⟩
  intro hz
  have hr := paired_unit_retraction
  rw [hz, map_zero] at hr
  rw [← hr, map_zero] at h
  norm_num at h

/-- The coefficients contain genuine four-torsion, without a flatness assumption. -/
example : (4 : ℤ) • e01 = 0 ∧ e01 ≠ 0 := by
  constructor
  · apply ULift.ext
    ext i j
    norm_num [matrixUnit, zsmul_eq_mul]
  · intro h
    exact e01_nonzero h

private lemma section_nonzero : sectionValue e01 ≠ 0 := by
  intro h
  have hh := section_coordinate e01
  rw [h, map_zero, map_zero] at hh
  exact e01_nonzero hh.symm

private abbrev C := smallEtaleGodementCoresolution.{0, 1} Y Q
private abbrev S := smallEtaleGodementAugmentedCoresolution.{0, 1} Y Q
private abbrev K := smallEtaleGodementSectionsComplex.{0, 1} Y Q

private def termSection (n : ℕ) : K.X n :=
  Γ.map (S.hom.app (SimplexCategory.mk n)) (sectionValue e01)

private lemma coface_section (n : ℕ) (i : Fin (n + 2)) :
    Γ.map (C.δ i) (termSection n) = termSection (n + 1) := by
  have h := S.hom.naturality (SimplexCategory.δ i)
  change (𝟙 Q) ≫ S.hom.app (SimplexCategory.mk (n + 1)) =
    S.hom.app (SimplexCategory.mk n) ≫ C.δ i at h
  rw [Category.id_comp] at h
  have hh := congrArg Γ.map h
  rw [Γ.map_comp] at hh
  have hv := ConcreteCategory.congr_hom hh (sectionValue e01)
  simp only [ConcreteCategory.comp_apply] at hv
  exact hv.symm

private lemma term_section_nonzero (n : ℕ) : termSection n ≠ 0 := by
  induction n with
  | zero =>
      let a := S.hom.app (SimplexCategory.mk 0)
      let _ : Mono a := by
        change Mono (S.hom.app (SimplexCategory.mk 0))
        rw [smallEtaleGodementAugmentedCoresolution_unit]
        exact smallEtaleGodementUnit_mono.{0, 1} Y Q
      have hmono : Mono (Γ.map a) := inferInstance
      have hinj := (AddCommGrpCat.mono_iff_injective (Γ.map a)).mp hmono
      intro h
      apply section_nonzero
      apply hinj
      change Γ.map a (sectionValue e01) = Γ.map a 0
      rw [map_zero]
      exact h
  | succ n ih =>
      let a := Γ.map (C.δ (0 : Fin (n + 2)))
      let r := Γ.map (C.σ (0 : Fin (n + 1)))
      have hsplit : a ≫ r = 𝟙 _ := by
        change Γ.map (C.δ (0 : Fin (n + 2))) ≫ Γ.map (C.σ (0 : Fin (n + 1))) = _
        rw [← Γ.map_comp, C.δ_comp_σ_self, Γ.map_id]
      let _ : IsSplitMono a := IsSplitMono.mk' { retraction := r, id := hsplit }
      have hinj := (AddCommGrpCat.mono_iff_injective a).mp (inferInstance : Mono a)
      intro h
      apply ih
      apply hinj
      change a (termSection n) = a 0
      rw [map_zero]
      exact (coface_section n 0).trans h

private lemma differential_zero : K.d 0 1 =
    Γ.map (C.δ (0 : Fin 2)) - Γ.map (C.δ (1 : Fin 2)) := by
  have hd : (smallEtaleGodementCochainComplex.{0, 1} Y Q).d 0 1 =
      ∑ i : Fin 2, (-1 : ℤ) ^ i.val • C.δ i := by
    change (AlternatingCofaceMapComplex.obj C).d 0 1 = _
    exact CochainComplex.of_d _ _ 0
  change Γ.map ((smallEtaleGodementCochainComplex.{0, 1} Y Q).d 0 1) = _
  rw [hd, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    Γ.map_add, Γ.map_neg, sub_eq_add_neg]

private lemma differential_one : K.d 1 2 =
    Γ.map (C.δ (0 : Fin 3)) - Γ.map (C.δ (1 : Fin 3)) + Γ.map (C.δ (2 : Fin 3)) := by
  have hd : (smallEtaleGodementCochainComplex.{0, 1} Y Q).d 1 2 =
      ∑ i : Fin 3, (-1 : ℤ) ^ i.val • C.δ i := by
    change (AlternatingCofaceMapComplex.obj C).d 1 2 = _
    exact CochainComplex.of_d _ _ 1
  change Γ.map ((smallEtaleGodementCochainComplex.{0, 1} Y Q).d 1 2) = _
  rw [hd, Fin.sum_univ_succ, Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_succ, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, Γ.map_add, Γ.map_neg, sub_eq_add_neg, add_assoc]

/-- The actual unit-created degree-zero section is nonzero and closed. -/
example : termSection 0 ≠ 0 ∧ K.d 0 1 (termSection 0) = 0 := by
  refine ⟨term_section_nonzero 0, ?_⟩
  rw [differential_zero]
  change Γ.map (C.δ (0 : Fin 2)) (termSection 0) -
    Γ.map (C.δ (1 : Fin 2)) (termSection 0) = 0
  rw [coface_section, coface_section, sub_self]

/-- The three signed cofaces send the degree-one augmentation section to a nonzero section. -/
example : K.d 1 2 (termSection 1) = termSection 2 ∧ K.d 1 2 (termSection 1) ≠ 0 := by
  have h : K.d 1 2 (termSection 1) = termSection 2 := by
    rw [differential_one]
    change (Γ.map (C.δ (0 : Fin 3)) (termSection 1) -
      Γ.map (C.δ (1 : Fin 3)) (termSection 1)) +
        Γ.map (C.δ (2 : Fin 3)) (termSection 1) = _
    rw [coface_section, coface_section, coface_section, sub_self, zero_add]
  exact ⟨h, fun hz => term_section_nonzero 2 (h.symm.trans hz)⟩

/-- Quasi-isomorphism of the full coaugmentation is proved by the general coresolution API. -/
example : QuasiIso (smallEtaleGodementCochainCoaugmentation.{0, 1} Y Q) :=
  smallEtaleGodementCochainCoaugmentation_quasiIso.{0, 1} Y Q

end SmallEtaleGodementResolutionTensorTests
