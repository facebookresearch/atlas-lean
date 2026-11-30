/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CoaugmentationH0Comparison
public import MathlibExt.CategoryTheory.Abelian.CoaugmentationCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.CoaugmentationH0CoefficientComparison
public import MathlibExt.CategoryTheory.Abelian.CoaugmentationCoefficientDiagrams
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Selected coaugmentation kernels with a nonflat tensor coefficient

The coefficient is ZMod6 over ℤ, and the source cochain has A×A in degree0 and A=ZMod4
in degree1, with differential q(x,y)=2x+y. Its coaugmentation k(z)=(z,−2z) is the actual
split kernel, with retraction fst and section z↦(0,z). Tensoring preserves this chosen
kernel through its native splitting, although it fails to preserve the kernel of ×6.

The pure tensor1 is mapped into an actual cycle and homology class before the H0 comparison.
A genuine integer-bilinear residue detector reads1 in ZMod2. Two distinct parallel arrows,
coefficient2 and3, kill and fix that class, respectively. Reindexing lifts the diagram
object universe while retaining its native morphisms. No comparison isomorphism is an input.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct ZeroObject
attribute [local instance] uliftCategory

namespace MathlibExtTest.CoaugmentationSelectedKernel

private abbrev C := ModuleCat.{0} ℤ
private abbrev N := ZMod 6
private abbrev A₀ := ZMod 4
private abbrev E := ZMod 2
private abbrev A : C := ModuleCat.of ℤ A₀
private abbrev P : C := ModuleCat.of ℤ (A₀ × A₀)
private abbrev coefficient : C := ModuleCat.of ℤ N
private abbrev U : C ⥤ C := tensorLeft coefficient

private def k : A ⟶ P := ModuleCat.ofHom
  ((LinearMap.id : A₀ →ₗ[ℤ] A₀).prod ((-2 : ℤ) • LinearMap.id))
private def q : P ⟶ A := ModuleCat.ofHom
  ((2 : ℤ) • LinearMap.fst ℤ A₀ A₀ + LinearMap.snd ℤ A₀ A₀)
private def r : P ⟶ A := ModuleCat.ofHom (LinearMap.fst ℤ A₀ A₀)
private def s : A ⟶ P := ModuleCat.ofHom (LinearMap.inr ℤ A₀ A₀)

private lemma k_q : k ≫ q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (2 : ℤ) • z + (-2 : ℤ) • z = 0
  simp only [neg_smul, add_neg_cancel]

private def row : ShortComplex C := ShortComplex.mk k q k_q
private def splitting : row.Splitting where
  r := r
  s := s
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (2 : ℤ) • (0 : A₀) + z = z
    simp only [smul_zero, zero_add]
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (x + 0, (-2 : ℤ) • x + ((2 : ℤ) • x + y)) = (x, y)
    simp only [add_zero, neg_smul, neg_add_cancel_left]

private instance selectedKernel : PreservesLimit (parallelPair q 0) U := by
  apply preservesLimit_of_preserves_limit_cone splitting.fIsKernel
  exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι k k_q) U).symm
    (splitting.map U).fIsKernel

private def objects : ℕ → C
  | 0 => P
  | 1 => A
  | _ + 2 => 0
private def differential : ∀ n, objects n ⟶ objects (n + 1)
  | 0 => q
  | _ + 1 => 0
private def I : CochainComplex C ℕ := CochainComplex.of objects differential (by
  intro n
  cases n with
  | zero => exact comp_zero
  | succ n => exact zero_comp)

private lemma I_d_zero : I.d 0 1 = q := by
  exact CochainComplex.of_d objects differential 0

private def ι : (CochainComplex.single₀ C).obj A ⟶ I :=
  (CochainComplex.fromSingle₀Equiv I A).symm ⟨k, by rw [I_d_zero, k_q]⟩
private lemma ι_zero : ι.f 0 = k :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private lemma coaugmentation_exact : (ShortComplex.mk (ι.f 0) (I.d 0 1)
    (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact := by
  simpa only [ι_zero, I_d_zero] using splitting.exact
private lemma coaugmentation_mono : Mono (ι.f 0) := by
  rw [ι_zero]
  exact splitting.mono_f
private instance selectedDifferential : PreservesLimit (parallelPair (I.d 0 1) 0) U := by
  rw [I_d_zero]
  infer_instance

private def residueSix : N →ₗ[ℤ] E :=
  (ZMod.castHom (by decide : 2 ∣ 6) E).toAddMonoidHom.toIntLinearMap
private def residueFour : A₀ →ₗ[ℤ] E :=
  (ZMod.castHom (by decide : 2 ∣ 4) E).toAddMonoidHom.toIntLinearMap
private def bilinear : N →ₗ[ℤ] A₀ →ₗ[ℤ] E where
  toFun x :=
    { toFun := fun y => residueSix x * residueFour y
      map_add' := by
        intro y z
        rw [map_add, mul_add]
      map_smul' := by
        intro n y
        rw [map_smul, mul_smul_comm] }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    change residueSix (x + z) * residueFour y =
      residueSix x * residueFour y + residueSix z * residueFour y
    rw [map_add, add_mul]
  map_smul' := by
    intro n x
    apply LinearMap.ext
    intro y
    change residueSix (n • x) * residueFour y = n • (residueSix x * residueFour y)
    rw [map_smul, smul_mul_assoc]
private def detector : U.obj A →ₗ[ℤ] E := TensorProduct.lift bilinear
private def unitTensor : U.obj A := (1 : N) ⊗ₜ[ℤ] (1 : A₀)
private lemma unit_value : detector unitTensor = 1 := by
  change residueSix 1 * residueFour 1 = 1
  change (ZMod.castHom (by decide : 2 ∣ 6) E) 1 *
    (ZMod.castHom (by decide : 2 ∣ 4) E) 1 = 1
  rw [map_one, map_one, one_mul]

private abbrev K := (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
private lemma mapped_closed : U.map k ≫ K.d 0 1 = 0 := by
  change U.map k ≫ U.map (I.d 0 1) = 0
  rw [I_d_zero, ← U.map_comp, k_q, U.map_zero]
private def cycleMap : U.obj A ⟶ K.cycles 0 :=
  K.liftCycles (U.map k) 1 (by simp) mapped_closed
private def rawCycle : K.cycles 0 := cycleMap.hom unitTensor
private def classOne : K.homology 0 := (K.homologyπ 0).hom rawCycle

private lemma raw_coordinate : cycleMap ≫ K.iCycles 0 ≫ U.map r = 𝟙 (U.obj A) := by
  rw [← Category.assoc, HomologicalComplex.liftCycles_i, ← U.map_comp,
    splitting.f_r, U.map_id]

private lemma classMap_unit : (U.mappedCoaugmentationClassMap I ι).hom unitTensor =
    classOne := by
  change (K.homologyπ 0).hom
    ((U.mappedCoaugmentationCycle I ι).hom unitTensor) = classOne
  have h : U.mappedCoaugmentationCycle I ι = cycleMap := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [CategoryTheory.Functor.mappedCoaugmentationCycle_i,
      HomologicalComplex.liftCycles_i, ι_zero]
  rw [h]
  rfl

private def comparison : U.obj A ≅ K.homology 0 :=
  U.mappedCoaugmentationH0Iso I ι coaugmentation_exact coaugmentation_mono
private def decodeClass : K.homology 0 →ₗ[ℤ] E := detector.comp comparison.inv.hom
private lemma comparison_unit : comparison.hom.hom unitTensor = classOne := classMap_unit
private lemma class_one_value : decodeClass classOne = 1 := by
  have h := ConcreteCategory.congr_hom comparison.hom_inv_id unitTensor
  change comparison.inv.hom (comparison.hom.hom unitTensor) = unitTensor at h
  rw [comparison_unit] at h
  change detector (comparison.inv.hom classOne) = 1
  rw [h, unit_value]

private def scalar (n : ℤ) : A ⟶ A := n • (𝟙 A)
private def cochainScalar (n : ℤ) : I ⟶ I := n • (𝟙 I)
private lemma scalar_square (n : ℤ) :
    (CochainComplex.single₀ C).map (scalar n) ≫ ι = ι ≫ cochainScalar n := by
  change (CochainComplex.single₀ C).map (n • (𝟙 A)) ≫ ι = ι ≫ (n • (𝟙 I))
  rw [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

private lemma six_zero (x : N) : (6 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul]
  norm_num
private lemma four_zero (x : A₀) : (4 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul]
  norm_num
private lemma two_tmul_zero (x : N) (y : A₀) :
    (2 : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
  have h6 : (6 : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
    rw [TensorProduct.smul_tmul', six_zero, TensorProduct.zero_tmul]
  have h4 : (4 : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
    rw [← TensorProduct.tmul_smul, four_zero, TensorProduct.tmul_zero]
  calc
    _ = (6 - 4 : ℤ) • (x ⊗ₜ[ℤ] y) := by norm_num
    _ = (6 : ℤ) • (x ⊗ₜ[ℤ] y) - (4 : ℤ) • (x ⊗ₜ[ℤ] y) := sub_smul _ _ _
    _ = 0 := by rw [h6, h4, sub_self]

private lemma two_tensor_zero (z : U.obj A) : (2 : ℤ) • z = 0 := by
  refine TensorProduct.inductionOn z (fun x y => two_tmul_zero x y) ?_
  intro x y hx hy
  rw [smul_add, hx, hy, zero_add]
private lemma three_tensor (z : U.obj A) : (3 : ℤ) • z = z := by
  rw [show (3 : ℤ) = 2 + 1 by rfl, add_smul, two_tensor_zero, one_smul, zero_add]
private lemma mapped_scalar (n : ℤ) (z : U.obj A) :
    (U.map (scalar n)).hom z = n • z := by
  change (U.map (n • (𝟙 A))).hom z = n • z
  rw [Functor.map_zsmul, U.map_id]
  rfl

private abbrev J := WalkingParallelPair
private def coefficientDiagram : J ⥤ C := parallelPair (scalar 2) (scalar 3)
private def cochainDiagram : J ⥤ CochainComplex C ℕ :=
  parallelPair (cochainScalar 2) (cochainScalar 3)
private def coaugmentationDiagram :
    coefficientDiagram ⋙ CochainComplex.single₀ C ⟶ cochainDiagram :=
  parallelPairHomMk ι ι (scalar_square 2) (scalar_square 3)

private def diagramComparison : coefficientDiagram ⋙ U ≅
    cochainDiagram ⋙ U.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0 :=
  U.mappedCoaugmentationH0NatIso coefficientDiagram cochainDiagram coaugmentationDiagram
    (by intro j; cases j <;> exact coaugmentation_exact)
    (by intro j; cases j <;> exact coaugmentation_mono)
    (by intro j; cases j <;> exact selectedDifferential)

private lemma diagram_zero_unit :
    (diagramComparison.hom.app WalkingParallelPair.zero).hom unitTensor = classOne :=
  classMap_unit
private lemma diagram_one_unit :
    (diagramComparison.hom.app WalkingParallelPair.one).hom unitTensor = classOne :=
  classMap_unit

private abbrev arrowMap (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :=
  ((cochainDiagram ⋙ U.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0).map f)

private lemma left_class : (arrowMap WalkingParallelPairHom.left).hom classOne = 0 := by
  have h := ConcreteCategory.congr_hom
    (diagramComparison.hom.naturality WalkingParallelPairHom.left) unitTensor
  change (diagramComparison.hom.app WalkingParallelPair.one).hom
      ((U.map (scalar 2)).hom unitTensor) =
    (arrowMap WalkingParallelPairHom.left).hom
      ((diagramComparison.hom.app WalkingParallelPair.zero).hom unitTensor) at h
  rw [mapped_scalar, two_tensor_zero, map_zero, diagram_zero_unit] at h
  exact h.symm
private lemma right_class :
    (arrowMap WalkingParallelPairHom.right).hom classOne = classOne := by
  have h := ConcreteCategory.congr_hom
    (diagramComparison.hom.naturality WalkingParallelPairHom.right) unitTensor
  change (diagramComparison.hom.app WalkingParallelPair.one).hom
      ((U.map (scalar 3)).hom unitTensor) =
    (arrowMap WalkingParallelPairHom.right).hom
      ((diagramComparison.hom.app WalkingParallelPair.zero).hom unitTensor) at h
  rw [mapped_scalar, three_tensor, diagram_one_unit, diagram_zero_unit] at h
  exact h.symm

private abbrev LiftedJ := ULift.{1} J
private def reindex : LiftedJ ⥤ J := ULift.downFunctor
private def liftedCoaugmentation :=
  CategoryTheory.Functor.reindexCoaugmentation reindex coefficientDiagram cochainDiagram
    coaugmentationDiagram
private def liftedClassMap := U.mappedCoaugmentationH0NatTrans
  (reindex ⋙ coefficientDiagram) (reindex ⋙ cochainDiagram) liftedCoaugmentation

private lemma lifted_unit :
    (liftedClassMap.app (ULift.up WalkingParallelPair.zero)).hom unitTensor = classOne := by
  change (U.mappedCoaugmentationClassMap I
    (liftedCoaugmentation.app (ULift.up WalkingParallelPair.zero))).hom unitTensor = classOne
  rw [CategoryTheory.Functor.reindexCoaugmentation_app]
  exact classMap_unit

private abbrev Z : C := ModuleCat.of ℤ ℤ
private def six : Z ⟶ Z := (6 : ℤ) • (𝟙 Z)
private lemma six_mono : Mono six := by
  apply (ModuleCat.mono_iff_injective six).2
  intro x y h
  change (6 : ℤ) • x = (6 : ℤ) • y at h
  rw [smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h
private lemma mapped_six_zero : U.map six = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N)
    ((6 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) z = 0
  refine TensorProduct.inductionOn z ?_ ?_
  · intro x y
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.smul_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', six_zero, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [map_add, hx, hy, zero_add]

private def integralUnit : U.obj Z := (1 : N) ⊗ₜ[ℤ] (1 : ℤ)
private def integralCoordinate : U.obj Z ≃ₗ[ℤ] N := TensorProduct.rid ℤ N
private lemma integral_unit_value : integralCoordinate integralUnit = 1 := by
  simp only [integralCoordinate, integralUnit, TensorProduct.rid_tmul, one_smul]

private lemma global_kernel_not_preserved : ¬ PreservesLimit (parallelPair six 0) U := by
  intro h
  let _ : PreservesLimit (parallelPair six 0) U := h
  let _ : Mono six := six_mono
  have hSource : IsZero (kernel six) := isZero_kernel_of_mono six
  have hMappedSource : IsZero (U.obj (kernel six)) := by
    apply (IsZero.iff_id_eq_zero _).2
    rw [← U.map_id, hSource.eq_zero_of_src, U.map_zero]
  have hTarget : IsZero (kernel (U.map six)) :=
    hMappedSource.of_iso (PreservesKernel.iso U six).symm
  have hι : IsIso (kernel.ι (U.map six)) := by
    rw [mapped_six_zero]
    infer_instance
  let _ := hι
  have hZero : IsZero (U.obj Z) := hTarget.of_iso (asIso (kernel.ι (U.map six))).symm
  have hz := ConcreteCategory.congr_hom (hZero.eq_zero_of_src (𝟙 (U.obj Z))) integralUnit
  change integralUnit = 0 at hz
  have hv := integral_unit_value
  rw [hz, map_zero] at hv
  norm_num at hv

private lemma coefficient_not_flat : ¬ Module.Flat ℤ N := by
  intro h
  let _ : Module.Flat ℤ N := h
  have hRegular : IsSMulRegular ℤ (6 : ℤ) := by
    change Function.Injective (fun z : ℤ => (6 : ℤ) * z)
    intro x y hxy
    exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) hxy
  have hBad : IsSMulRegular N (algebraMap ℤ N (6 : ℤ)) := hRegular.of_flat
  have hCast : algebraMap ℤ N (6 : ℤ) = 0 := by norm_num
  rw [hCast] at hBad
  have hz : (0 : N) = 1 := hBad (by simp only [zero_smul])
  norm_num at hz

private lemma class_nonzero : classOne ≠ 0 := by
  intro h
  have hv := class_one_value
  rw [h, map_zero] at hv
  norm_num at hv

/-- The actual degree-zero differential is nonzero, and the signed coaugmentation lies in it. -/
example : k ≫ q = 0 ∧ k.hom (1 : A₀) = (1, (-2 : ℤ) • (1 : A₀)) ∧
    q.hom ((1 : A₀), 0) = 2 ∧ q.hom ((1 : A₀), 0) ≠ 0 := by
  refine ⟨k_q, rfl, ?_, ?_⟩
  · change (2 : ℤ) • (1 : A₀) + 0 = 2
    norm_num
  · change (2 : ℤ) • (1 : A₀) + 0 ≠ 0
    norm_num

/-- Source exactness and monicity, together with chosen-kernel preservation, are earned data. -/
example : row.Exact ∧ Mono (ι.f 0) ∧
    PreservesLimit (parallelPair (I.d 0 1) 0) U :=
  ⟨splitting.exact, coaugmentation_mono, selectedDifferential⟩

/-- The tensor coefficient is nonflat: the regular integer6 becomes a zero mapped arrow. -/
example : ¬ Module.Flat ℤ N ∧ Mono six ∧ U.map six = 0 :=
  ⟨coefficient_not_flat, six_mono, mapped_six_zero⟩

/-- The raw tensor point is detected independently, before the comparison is used. -/
example : detector unitTensor = 1 ∧ unitTensor ≠ 0 := by
  refine ⟨unit_value, ?_⟩
  intro h
  have hv := unit_value
  rw [h, map_zero] at hv
  norm_num at hv

/-- The independently lifted raw cycle has first coordinate1 and is nonzero. -/
example : detector ((U.map r).hom ((K.iCycles 0).hom rawCycle)) = 1 ∧ rawCycle ≠ 0 := by
  have h := ConcreteCategory.congr_hom raw_coordinate unitTensor
  change (U.map r).hom ((K.iCycles 0).hom rawCycle) = unitTensor at h
  refine ⟨by rw [h, unit_value], ?_⟩
  intro hz
  have hv := congrArg detector h
  rw [hz, map_zero, map_zero, map_zero, unit_value] at hv
  norm_num at hv

/-- The conditional H0 comparison sends the preformed tensor to its actual nonzero class. -/
example : comparison.hom.hom unitTensor = classOne ∧
    decodeClass classOne = 1 ∧ classOne ≠ 0 :=
  ⟨comparison_unit, class_one_value, class_nonzero⟩

/-- The two parallel input arrows are actual different coaugmentation maps. -/
example : (CochainComplex.single₀ C).map (scalar 2) ≫ ι = ι ≫ cochainScalar 2 ∧
    (CochainComplex.single₀ C).map (scalar 3) ≫ ι = ι ≫ cochainScalar 3 ∧
    scalar 2 ≠ scalar 3 := by
  refine ⟨scalar_square 2, scalar_square 3, ?_⟩
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : A₀)
  change (2 : ℤ) • (1 : A₀) = (3 : ℤ) • (1 : A₀) at hv
  norm_num at hv

/-- The actual left H0 arrow kills the unit class; the independently defined decoder reads0. -/
example : (arrowMap WalkingParallelPairHom.left).hom classOne = 0 ∧
    decodeClass ((arrowMap WalkingParallelPairHom.left).hom classOne) = 0 := by
  refine ⟨left_class, ?_⟩
  rw [left_class, map_zero]

/-- The actual right H0 arrow fixes that nonzero class, with decoder value1. -/
example : (arrowMap WalkingParallelPairHom.right).hom classOne = classOne ∧
    decodeClass ((arrowMap WalkingParallelPairHom.right).hom classOne) = 1 := by
  refine ⟨right_class, ?_⟩
  rw [right_class, class_one_value]

/-- The two output arrows remain distinguishable by the preformed class. -/
example : arrowMap WalkingParallelPairHom.left ≠ arrowMap WalkingParallelPairHom.right := by
  intro h
  have hv := ConcreteCategory.congr_hom h classOne
  rw [left_class, right_class] at hv
  exact class_nonzero hv.symm

/-- The lifted index has larger object universe while reindexing preserves the actual class. -/
example : (Functor.associator reindex coefficientDiagram U).hom ≫
      whiskerLeft reindex
        (U.mappedCoaugmentationH0NatTrans coefficientDiagram cochainDiagram
          coaugmentationDiagram) =
    liftedClassMap ≫ (Functor.associator reindex cochainDiagram
      (U.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0)).hom ∧
    decodeClass ((liftedClassMap.app (ULift.up WalkingParallelPair.zero)).hom unitTensor) = 1 := by
  refine ⟨?_, ?_⟩
  · exact U.mappedCoaugmentationH0NatTrans_reindex reindex coefficientDiagram cochainDiagram
      coaugmentationDiagram
  · rw [lifted_unit, class_one_value]

/-- Preserving the chosen split differential does not imply global kernel preservation. -/
example : PreservesLimit (parallelPair q 0) U ∧
    ¬ PreservesLimit (parallelPair six 0) U :=
  ⟨selectedKernel, global_kernel_not_preserved⟩

end MathlibExtTest.CoaugmentationSelectedKernel

namespace MathlibExtTest.CoaugmentationSelectedKernel.CoefficientChange

private abbrev coefficientTwo : C := ModuleCat.of ℤ E
private abbrev V : C ⥤ C := tensorLeft coefficientTwo

private def sectionAdd : E →+ N where
  toFun x := (x.val : N) * 3
  map_zero' := by norm_num
  map_add' := by decide
private def section : E →ₗ[ℤ] N := sectionAdd.toIntLinearMap
private def reduceCoefficient : coefficient ⟶ coefficientTwo := ModuleCat.ofHom residueSix
private def sectionCoefficient : coefficientTwo ⟶ coefficient := ModuleCat.ofHom section
private def γ : U ⟶ V := (tensoringLeft C).map reduceCoefficient
private def δ : V ⟶ U := (tensoringLeft C).map sectionCoefficient

private lemma reduce_section : ∀ x : E, residueSix (section x) = x := by decide
private lemma section_reduce : ∀ x : N, section (residueSix x) = (3 : ℤ) • x := by decide
private lemma section_one : section (1 : E) = (3 : N) := by norm_num [section, sectionAdd]

private instance targetSelectedKernel : PreservesLimit (parallelPair q 0) V := by
  apply preservesLimit_of_preserves_limit_cone splitting.fIsKernel
  exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι k k_q) V).symm
    (splitting.map V).fIsKernel
private instance targetSelectedDifferential :
    PreservesLimit (parallelPair (I.d 0 1) 0) V := by
  rw [I_d_zero]
  infer_instance

private abbrev targetK := (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
private def targetUnit : V.obj A := (1 : E) ⊗ₜ[ℤ] (1 : A₀)
private lemma targetClosed : V.map k ≫ targetK.d 0 1 = 0 := by
  change V.map k ≫ V.map (I.d 0 1) = 0
  rw [I_d_zero, ← V.map_comp, k_q, V.map_zero]
private def targetCycleMap : V.obj A ⟶ targetK.cycles 0 :=
  targetK.liftCycles (V.map k) 1 (by simp) targetClosed
private def targetCycle : targetK.cycles 0 := targetCycleMap.hom targetUnit
private def targetClass : targetK.homology 0 := (targetK.homologyπ 0).hom targetCycle

private def targetBilinear : E →ₗ[ℤ] A₀ →ₗ[ℤ] E where
  toFun x :=
    { toFun := fun y => x * residueFour y
      map_add' := by intro y z; rw [map_add, mul_add]
      map_smul' := by intro n y; rw [map_smul, mul_smul_comm] }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    exact add_mul x z (residueFour y)
  map_smul' := by
    intro n x
    apply LinearMap.ext
    intro y
    exact smul_mul_assoc n x (residueFour y)
private def targetDetector : V.obj A →ₗ[ℤ] E := TensorProduct.lift targetBilinear
private lemma target_unit_value : targetDetector targetUnit = 1 := by
  change (1 : E) * residueFour 1 = 1
  change (1 : E) * (ZMod.castHom (by decide : 2 ∣ 4) E) 1 = 1
  rw [map_one, one_mul]

private lemma target_classMap_unit :
    (V.mappedCoaugmentationClassMap I ι).hom targetUnit = targetClass := by
  change (targetK.homologyπ 0).hom
    ((V.mappedCoaugmentationCycle I ι).hom targetUnit) = targetClass
  have h : V.mappedCoaugmentationCycle I ι = targetCycleMap := by
    apply (cancel_mono (targetK.iCycles 0)).mp
    rw [Functor.mappedCoaugmentationCycle_i, HomologicalComplex.liftCycles_i, ι_zero]
  rw [h]
  rfl
private def targetComparison : V.obj A ≅ targetK.homology 0 :=
  V.mappedCoaugmentationH0Iso I ι coaugmentation_exact coaugmentation_mono
private def targetDecode : targetK.homology 0 →ₗ[ℤ] E :=
  targetDetector.comp targetComparison.inv.hom
private lemma target_class_value : targetDecode targetClass = 1 := by
  have h := ConcreteCategory.congr_hom targetComparison.hom_inv_id targetUnit
  change targetComparison.inv.hom (targetComparison.hom.hom targetUnit) = targetUnit at h
  rw [target_classMap_unit] at h
  change targetDetector (targetComparison.inv.hom targetClass) = 1
  rw [h, target_unit_value]
private lemma target_class_nonzero : targetClass ≠ 0 := by
  intro h
  have hv := target_class_value
  rw [h, map_zero] at hv
  norm_num at hv

private lemma gamma_unit : (γ.app A).hom unitTensor = targetUnit := by
  change residueSix (1 : N) ⊗ₜ[ℤ] (1 : A₀) = targetUnit
  have h : residueSix (1 : N) = (1 : E) := map_one (ZMod.castHom (by decide : 2 ∣ 6) E)
  rw [h]
  rfl
private lemma delta_unit : (δ.app A).hom targetUnit = unitTensor := by
  change section (1 : E) ⊗ₜ[ℤ] (1 : A₀) = unitTensor
  rw [section_one]
  have h : (3 : ℤ) • unitTensor = (3 : N) ⊗ₜ[ℤ] (1 : A₀) := by
    rw [TensorProduct.smul_tmul']
    change ((3 : ℤ) • (1 : N)) ⊗ₜ[ℤ] (1 : A₀) = _
    norm_num
  exact h.symm.trans (three_tensor unitTensor)

private lemma gamma_delta : γ ≫ δ = (3 : ℤ) • (𝟙 U) := by
  apply NatTrans.ext
  intro Z'
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro x y
  change section (residueSix x) ⊗ₜ[ℤ] y = (3 : ℤ) • (x ⊗ₜ[ℤ] y)
  rw [section_reduce, TensorProduct.smul_tmul']
private lemma delta_gamma : δ ≫ γ = 𝟙 V := by
  apply NatTrans.ext
  intro Z'
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro x y
  change residueSix (section x) ⊗ₜ[ℤ] y = x ⊗ₜ[ℤ] y
  rw [reduce_section]

private abbrev gammaH0 := HomologicalComplex.homologyMap
  ((γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0
private abbrev deltaH0 := HomologicalComplex.homologyMap
  ((δ.mapHomologicalComplex (ComplexShape.up ℕ)).app I) 0
private lemma gamma_class : gammaH0.hom classOne = targetClass := by
  have h := ConcreteCategory.congr_hom
    (γ.mappedCoaugmentationClassMap_naturality I ι) unitTensor
  change (V.mappedCoaugmentationClassMap I ι).hom ((γ.app A).hom unitTensor) =
    gammaH0.hom ((U.mappedCoaugmentationClassMap I ι).hom unitTensor) at h
  rw [gamma_unit, target_classMap_unit, classMap_unit] at h
  exact h.symm
private lemma delta_class : deltaH0.hom targetClass = classOne := by
  have h := ConcreteCategory.congr_hom
    (δ.mappedCoaugmentationClassMap_naturality I ι) targetUnit
  change (U.mappedCoaugmentationClassMap I ι).hom ((δ.app A).hom targetUnit) =
    deltaH0.hom ((V.mappedCoaugmentationClassMap I ι).hom targetUnit) at h
  rw [delta_unit, classMap_unit, target_classMap_unit] at h
  exact h.symm

private def killedTensor : U.obj Z := (2 : N) ⊗ₜ[ℤ] (1 : ℤ)
private lemma killed_tensor_value : integralCoordinate killedTensor = (2 : N) := by
  simp only [integralCoordinate, killedTensor, TensorProduct.rid_tmul, one_smul]
private lemma gamma_killed : (γ.app Z).hom killedTensor = 0 := by
  change residueSix (2 : N) ⊗ₜ[ℤ] (1 : ℤ) = 0
  have h : residueSix (2 : N) = (0 : E) := by
    change (ZMod.castHom (by decide : 2 ∣ 6) E) 2 = 0
    norm_num
  rw [h, TensorProduct.zero_tmul]
private lemma gamma_not_iso : ¬ IsIso γ := by
  intro h
  let _ : IsIso γ := h
  have hm : Mono (γ.app Z) := inferInstance
  have hz : killedTensor = 0 :=
    (ModuleCat.mono_iff_injective (γ.app Z)).mp hm (by
      rw [gamma_killed, map_zero])
  have hv := killed_tensor_value
  rw [hz, map_zero] at hv
  norm_num at hv

private def targetDiagramComparison : coefficientDiagram ⋙ V ≅
    cochainDiagram ⋙ V.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0 :=
  V.mappedCoaugmentationH0NatIso coefficientDiagram cochainDiagram coaugmentationDiagram
    (by intro j; cases j <;> exact coaugmentation_exact)
    (by intro j; cases j <;> exact coaugmentation_mono)
    (by intro j; cases j <;> exact targetSelectedDifferential)
private lemma diagram_coefficient_square :
    whiskerRight coefficientDiagram γ ≫ targetDiagramComparison.hom =
      diagramComparison.hom ≫ whiskerLeft cochainDiagram
        (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0)) := by
  exact γ.mappedCoaugmentationH0NatIso_naturality coefficientDiagram cochainDiagram
    coaugmentationDiagram
    (by intro j; cases j <;> exact coaugmentation_exact)
    (by intro j; cases j <;> exact coaugmentation_mono)
    (by intro j; cases j <;> exact selectedDifferential)
    (by intro j; cases j <;> exact targetSelectedDifferential)

private def liftedTargetClassMap := V.mappedCoaugmentationH0NatTrans
  (reindex ⋙ coefficientDiagram) (reindex ⋙ cochainDiagram) liftedCoaugmentation
private lemma lifted_gamma_unit :
    ((whiskerRight (reindex ⋙ coefficientDiagram) γ ≫ liftedTargetClassMap).app
      (ULift.up WalkingParallelPair.zero)).hom unitTensor = targetClass := by
  change (V.mappedCoaugmentationClassMap I
    (liftedCoaugmentation.app (ULift.up WalkingParallelPair.zero))).hom
      ((γ.app A).hom unitTensor) = targetClass
  rw [gamma_unit, Functor.reindexCoaugmentation_app]
  exact target_classMap_unit

private abbrev W : C ⥤ C := tensorRight coefficient
private def tensorSideIso : U ≅ W := tensorLeftIsoTensorRight coefficient
private abbrev rightK := (W.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
private def rightUnit : W.obj A := (1 : A₀) ⊗ₜ[ℤ] (1 : N)
private lemma rightClosed : W.map k ≫ rightK.d 0 1 = 0 := by
  change W.map k ≫ W.map (I.d 0 1) = 0
  rw [I_d_zero, ← W.map_comp, k_q, W.map_zero]
private def rightCycleMap : W.obj A ⟶ rightK.cycles 0 :=
  rightK.liftCycles (W.map k) 1 (by simp) rightClosed
private def rightCycle : rightK.cycles 0 := rightCycleMap.hom rightUnit
private def rightClass : rightK.homology 0 := (rightK.homologyπ 0).hom rightCycle
private lemma right_unit_image :
    (tensorSideIso.hom.app A).hom unitTensor = rightUnit := by
  change (TensorProduct.comm ℤ N A₀) ((1 : N) ⊗ₜ[ℤ] (1 : A₀)) = rightUnit
  exact TensorProduct.comm_tmul _ _
private lemma right_classMap_unit :
    (W.mappedCoaugmentationClassMap I ι).hom rightUnit = rightClass := by
  change (rightK.homologyπ 0).hom
    ((W.mappedCoaugmentationCycle I ι).hom rightUnit) = rightClass
  have h : W.mappedCoaugmentationCycle I ι = rightCycleMap := by
    apply (cancel_mono (rightK.iCycles 0)).mp
    rw [Functor.mappedCoaugmentationCycle_i, HomologicalComplex.liftCycles_i, ι_zero]
  rw [h]
  rfl
private def rightComparison : U.obj A ≅ rightK.homology 0 :=
  tensorSideIso.coefficientCoaugmentationH0Iso I ι coaugmentation_exact coaugmentation_mono
private def rightDecode : rightK.homology 0 →ₗ[ℤ] E := detector.comp rightComparison.inv.hom
private lemma right_comparison_unit : rightComparison.hom.hom unitTensor = rightClass := by
  change (W.mappedCoaugmentationClassMap I ι).hom
    ((tensorSideIso.hom.app A).hom unitTensor) = rightClass
  rw [right_unit_image]
  exact right_classMap_unit
private lemma right_class_value : rightDecode rightClass = 1 := by
  have h := ConcreteCategory.congr_hom rightComparison.hom_inv_id unitTensor
  change rightComparison.inv.hom (rightComparison.hom.hom unitTensor) = unitTensor at h
  rw [right_comparison_unit] at h
  change detector (rightComparison.inv.hom rightClass) = 1
  rw [h, unit_value]

/-- The target tensor and class are formed and detected before coefficient transport. -/
example : targetDetector targetUnit = 1 ∧ targetDecode targetClass = 1 ∧ targetClass ≠ 0 :=
  ⟨target_unit_value, target_class_value, target_class_nonzero⟩

/-- Coefficient reduction sends the old class to the independently formed target class. -/
example : gammaH0.hom classOne = targetClass ∧ targetDecode (gammaH0.hom classOne) = 1 := by
  refine ⟨gamma_class, ?_⟩
  rw [gamma_class, target_class_value]

/-- The section is additive, sends1 to3, and returns the target class to the original class. -/
example : section (1 : E) = 3 ∧ deltaH0.hom targetClass = classOne ∧
    decodeClass (deltaH0.hom targetClass) = 1 := by
  refine ⟨section_one, delta_class, ?_⟩
  rw [delta_class, class_one_value]

/-- Coefficient compositions are a projector and a retraction, fixing these H0 classes. -/
example : γ ≫ δ = (3 : ℤ) • (𝟙 U) ∧ δ ≫ γ = 𝟙 V ∧
    deltaH0.hom (gammaH0.hom classOne) = classOne ∧
    gammaH0.hom (deltaH0.hom targetClass) = targetClass := by
  refine ⟨gamma_delta, delta_gamma, ?_, ?_⟩
  · rw [gamma_class, delta_class]
  · rw [delta_class, gamma_class]

/-- The chosen-kernel H0 square decodes to the actual coefficient component. -/
example : (comparison.hom ≫ gammaH0 ≫ targetComparison.inv).hom unitTensor = targetUnit ∧
    targetDetector ((comparison.hom ≫ gammaH0 ≫ targetComparison.inv).hom unitTensor) = 1 := by
  have h := ConcreteCategory.congr_hom
    (γ.mappedCoaugmentationH0Iso_conjugate I ι coaugmentation_exact coaugmentation_mono)
    unitTensor
  change (comparison.hom ≫ gammaH0 ≫ targetComparison.inv).hom unitTensor =
    (γ.app A).hom unitTensor at h
  have hv := h.trans gamma_unit
  exact ⟨hv, (congrArg targetDetector hv).trans target_unit_value⟩

/-- Coefficient change is not a global isomorphism: it kills an independently detected tensor2. -/
example : ¬ IsIso γ ∧ integralCoordinate killedTensor = 2 ∧
    killedTensor ≠ 0 ∧ (γ.app Z).hom killedTensor = 0 := by
  refine ⟨gamma_not_iso, killed_tensor_value, ?_, gamma_killed⟩
  intro h
  have hv := killed_tensor_value
  rw [h, map_zero] at hv
  norm_num at hv

/-- Native single-complex comparisons make coefficients commute with coaugmentation. -/
example : (CochainComplex.single₀ C).map (γ.app A) ≫ V.coefficientMappedCoaugmentation I ι =
    U.coefficientMappedCoaugmentation I ι ≫
      (γ.mapHomologicalComplex (ComplexShape.up ℕ)).app I :=
  γ.coefficientMappedCoaugmentation_naturality I ι

/-- Diagram/reindex and structural tensor-side comparisons use actual classes. -/
example : whiskerRight coefficientDiagram γ ≫ targetDiagramComparison.hom =
      diagramComparison.hom ≫ whiskerLeft cochainDiagram
        (whiskerRight (γ.mapHomologicalComplex (ComplexShape.up ℕ))
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0)) ∧
    targetDecode
      (((whiskerRight (reindex ⋙ coefficientDiagram) γ ≫ liftedTargetClassMap).app
        (ULift.up WalkingParallelPair.zero)).hom unitTensor) = 1 ∧
    rightComparison = comparison ≪≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0).mapIso
        ((tensorSideIso.mapHomologicalComplex (ComplexShape.up ℕ)).app I) ∧
    rightDecode rightClass = 1 := by
  refine ⟨diagram_coefficient_square, ?_, ?_, right_class_value⟩
  · rw [lifted_gamma_unit, target_class_value]
  · exact tensorSideIso.coefficientCoaugmentationH0Iso_eq_native I ι
      coaugmentation_exact coaugmentation_mono

end MathlibExtTest.CoaugmentationSelectedKernel.CoefficientChange
