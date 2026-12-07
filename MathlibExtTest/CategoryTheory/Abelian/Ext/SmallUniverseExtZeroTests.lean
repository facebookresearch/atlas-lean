/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.RightDerivedExtZero
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Tactic.NormNum

/-!
# Small Ext-zero coefficients on a full sheaf category

The source category has Hom universe one while its Ext and derived
coefficient groups stay in universe zero. The class and resolution cocycle
are formed by native Ext before the comparison. The input class uses the
native resolution and kernel charts. An independent section-coordinate
reader checks multiplication by three and the two coefficient-two routes
with value six.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace MathlibExtTest.SmallUniverseExtZero

private abbrev Ω := SeparableClosure ℚ
private abbrev X : Scheme.{0} := Spec (.of Ω)
private abbrev C := Sheaf X.smallEtaleTopology AddCommGrpCat.{0}
private abbrev M : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
private abbrev Φ := pointSmallEtale (𝟙 X)
private abbrev Z : C := Φ.skyscraperSheaf M
private abbrev T : X.Etale := Scheme.Etale.mk (𝟙 X)
private def coordinate : Φ.fiber.obj T := Over.homMk (𝟙 X) (by simp)
private def diagonal : M ⟶ Z.obj.obj (op T) := Pi.lift (fun _ ↦ 𝟙 M)

private def read (a : Ext.{0} Z Z 0) : ℤ :=
  (diagonal ≫ (Ext.addEquiv₀ a).hom.app (op T) ≫ Pi.π _ coordinate).hom (1 : ℤ)

private def qOne : Ext.{0} Z Z 0 := Ext.mk₀ (𝟙 Z)
private def qThree : Ext.{0} Z Z 0 := Ext.mk₀ ((3 : ℤ) • 𝟙 Z)
private def coefficientTwo : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

private theorem read_scalar (n : ℤ) : read (Ext.mk₀ (n • 𝟙 Z)) = n := by
  have he : Ext.addEquiv₀ (Ext.mk₀ (n • 𝟙 Z)) = n • 𝟙 Z :=
    Ext.addEquiv₀.apply_symm_apply (n • 𝟙 Z)
  have h : diagonal ≫ (n • 𝟙 Z).hom.app (op T) ≫ Pi.π _ coordinate = n • 𝟙 M := by
    let P : AddCommGrpCat.{0} := ∏ᶜ (fun (_ : Φ.fiber.obj T) ↦ M)
    let d : M ⟶ P := Pi.lift (fun _ ↦ 𝟙 M)
    let p : P ⟶ M := Pi.π _ coordinate
    change d ≫ (n • 𝟙 P) ≫ p = n • 𝟙 M
    have hs : (n • 𝟙 P) ≫ p = n • p :=
      (Preadditive.zsmul_comp (𝟙 P) p n).trans
        (congrArg (fun a : P ⟶ M ↦ n • a) (Category.id_comp p))
    have hd : d ≫ p = 𝟙 M := Pi.lift_comp_π (fun _ ↦ 𝟙 M) coordinate
    exact (congrArg (fun a : P ⟶ M ↦ d ≫ a) hs).trans
      ((Preadditive.comp_zsmul d p n).trans (congrArg (fun a : M ⟶ M ↦ n • a) hd))
  dsimp only [read]
  rw [he, h]
  change n • (1 : ℤ) = n
  simp only [zsmul_eq_mul, mul_one, Int.cast_eq]

private theorem read_zero : read (0 : Ext.{0} Z Z 0) = 0 := by
  simpa only [zero_smul, Ext.mk₀_zero] using read_scalar 0

private instance sourceExt : HasExt.{0} C := inferInstance
private instance sourceResolutions : HasInjectiveResolutions C := inferInstance
private abbrev I := injectiveResolution Z
private abbrev E₀ : C ⥤ AddCommGrpCat.{0} := Abelian.extFunctorObj.{0} Z 0
private abbrev K := (E₀.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
private abbrev S := K.sc 0

private def nativeCycleExists :
    ∃ (f : Z ⟶ I.cocomplex.X 0) (hf : f ≫ I.cocomplex.d 0 1 = 0),
      I.extMk f 1 rfl hf = qThree := I.extMk_surjective qThree 1 rfl

private def cycle : Z ⟶ I.cocomplex.X 0 := nativeCycleExists.choose
private theorem cycle_condition : cycle ≫ I.cocomplex.d 0 1 = 0 :=
  nativeCycleExists.choose_spec.choose
private theorem cycle_class : I.extMk cycle 1 rfl cycle_condition = qThree :=
  nativeCycleExists.choose_spec.choose_spec

private def rawKernel : S.g.hom.ker := by
  refine ⟨Ext.mk₀ cycle, ?_⟩
  change (Ext.mk₀ cycle).comp
    (Ext.mk₀ (I.cocomplex.d 0 ((ComplexShape.up ℕ).next 0))) (add_zero 0) = 0
  rw [Ext.mk₀_comp_mk₀]
  have hn : (ComplexShape.up ℕ).next 0 = 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk 0 1 rfl)
  have h : cycle ≫ I.cocomplex.d 0 ((ComplexShape.up ℕ).next 0) = 0 := by
    exact hn.symm ▸ cycle_condition
  rw [h, Ext.mk₀_zero]

private def rawHomology : S.homology := S.homologyπ (S.abCyclesIso.inv rawKernel)
private def rawDerivedClass : (E₀.rightDerived 0).obj Z :=
  (I.isoRightDerivedObj E₀ 0).inv rawHomology
private def comparison := Abelian.rightDerivedExtZeroIso.{0} Z 0
private def throughClass : Ext.{0} Z Z 0 := comparison.hom.app Z rawDerivedClass

private theorem native_input_chart : comparison.inv.app Z qThree = rawDerivedClass := by
  have h := ExtZeroResolution.rightDerivedObjIso_inv_extMk.{0} Z I 0 cycle cycle_condition
  rw [cycle_class, ExtZeroResolution.homologyData_cyclesIso] at h
  have hk : ExtZeroResolution.cycleOfHom.{0} Z I 0 cycle cycle_condition = rawKernel := by
    apply Subtype.ext
    rfl
  rw [hk] at h
  exact h

private theorem through_class : throughClass = qThree := by
  have h := ConcreteCategory.congr_hom (comparison.inv_hom_id_app Z) qThree
  change comparison.hom.app Z (comparison.inv.app Z qThree) = qThree at h
  exact (congrArg (comparison.hom.app Z) native_input_chart).symm.trans h

private def sourceTwoRoute : Ext.{0} Z Z 0 :=
  comparison.hom.app Z ((E₀.rightDerived 0).map coefficientTwo rawDerivedClass)
private def targetTwoRoute : Ext.{0} Z Z 0 :=
  qThree.comp (Ext.mk₀ coefficientTwo) (add_zero 0)

private theorem actual_naturality : sourceTwoRoute = targetTwoRoute := by
  have h := ConcreteCategory.congr_hom (comparison.hom.naturality coefficientTwo) rawDerivedClass
  change sourceTwoRoute = throughClass.comp (Ext.mk₀ coefficientTwo) (add_zero 0) at h
  rw [through_class] at h
  exact h

private theorem target_two_scalar : targetTwoRoute = Ext.mk₀ ((6 : ℤ) • 𝟙 Z) := by
  change (Ext.mk₀ ((3 : ℤ) • 𝟙 Z)).comp
    (Ext.mk₀ ((2 : ℤ) • 𝟙 Z)) (add_zero 0) = Ext.mk₀ ((6 : ℤ) • 𝟙 Z)
  rw [Ext.mk₀_comp_mk₀]
  congr 1
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul]
  norm_num

example : Category.{1} C := inferInstance
example : HasExt.{0} C := inferInstance
example : C ⥤ AddCommGrpCat.{0} := E₀
example : read qOne = 1 := by
  simpa only [qOne, one_smul] using read_scalar 1
example : read qThree = 3 := read_scalar 3

example : qThree ≠ qOne := by
  intro h
  have hv := congrArg read h
  have hthree : read qThree = 3 := read_scalar 3
  have hone : read qOne = 1 := by
    simpa only [qOne, one_smul] using read_scalar 1
  rw [hthree, hone] at hv
  norm_num at hv

example : read throughClass = 3 := by
  rw [through_class]
  exact read_scalar 3

example : rawDerivedClass ≠ 0 := by
  intro h
  have hz : throughClass = (0 : Ext.{0} Z Z 0) :=
    (congrArg (comparison.hom.app Z) h).trans ((comparison.hom.app Z).hom.map_zero)
  have hv : read throughClass = 0 := (congrArg read hz).trans read_zero
  have hthree : read throughClass = 3 :=
    (congrArg read through_class).trans (read_scalar 3)
  have hfalse : (3 : ℤ) = 0 := hthree.symm.trans hv
  norm_num at hfalse

example : read sourceTwoRoute = 6 := by
  rw [actual_naturality, target_two_scalar]
  exact read_scalar 6

example : read targetTwoRoute = 6 := by
  rw [target_two_scalar]
  exact read_scalar 6

example : sourceTwoRoute = targetTwoRoute := actual_naturality

end MathlibExtTest.SmallUniverseExtZero
