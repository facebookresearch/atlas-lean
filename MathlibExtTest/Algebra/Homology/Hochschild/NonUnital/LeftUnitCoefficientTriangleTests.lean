/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.LeftUnitCoefficientTriangleFunctor
import MathlibExtTest.Algebra.Homology.Hochschild.NonUnital.SBIProviderMatrixBoundaryTests
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Nonflat left-unit coefficient triangles and a nonunit-preserving map

F₂[T] is a nonflat ℤ-module with left unit 1. Its actual zero nonunital
algebra map sends that unit to 0. It kills a nonzero native Hochschild word
and the corresponding nonflat coefficient tensor; the identity maps preserve
their coordinate 1. The earned SBI diagram and native coefficient triangle
comparisons remain natural for this nonunit-preserving map. The imported
matrix-provider controls retain their original public source unchanged.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.LeftUnitCoefficientTriangleTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev Mobj := ModuleCat.of ℤ A
private def obj : LeftUnitAlgebra ℤ where
  carrier := A
  hasLeftUnit := ⟨1, one_mul⟩
private def z : obj ⟶ obj := (0 : A →ₙₐ[ℤ] A)
private def pair : LeftUnitAlgebra ℤ × ModuleCat ℤ := (obj, Mobj)
private def pairMap : pair ⟶ pair := (z, 𝟙 Mobj)

private def word0 (x : A) : NonUnital.chainLevel ℤ A A 0 :=
  x ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def headRead : NonUnital.chainLevel ℤ A A 0 →ₗ[ℤ] F :=
  ((Polynomial.lcoeff F 1).restrictScalars ℤ).comp (zeroEquiv ℤ A A).toLinearMap
private def tensorRead :
    A ⊗[ℤ] NonUnital.chainLevel ℤ A A 0 →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp
    (TensorProduct.map ((Polynomial.lcoeff F 1).restrictScalars ℤ) headRead)

private theorem headRead_word0 (x : A) : headRead (word0 x) = x.coeff 1 := by
  simp [headRead, word0, zeroEquiv_tprod]

private theorem tensorRead_word0 (m x : A) :
    tensorRead (m ⊗ₜ[ℤ] word0 x) = m.coeff 1 * x.coeff 1 := by
  simp [tensorRead, headRead_word0]

example : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : A => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : A) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

example : z (1 : A) = 0 := rfl

example : z (1 : A) ≠ 1 := zero_ne_one

example : z ≠ 𝟙 obj := by
  intro h
  have hv := congrArg (fun q : obj ⟶ obj => q (1 : A)) h
  exact zero_ne_one hv

example : headRead (word0 Polynomial.X) = 1 := by
  rw [headRead_word0]
  norm_num

example : word0 (Polynomial.X : A) ≠ 0 := by
  intro h
  have hv := congrArg headRead h
  rw [headRead_word0] at hv
  norm_num at hv

private theorem actual_zero_word0 :
    ((cyclicBComplexHom z).f 0).hom (word0 Polynomial.X) = 0 := by
  rw [cyclicBComplexHom_f]
  change TensorPower.consLevelMap (0 : A →ₗ[ℤ] A) 0 (word0 Polynomial.X) = 0
  simp [TensorPower.consLevelMap, word0, TensorProduct.map_tmul]

example : ((cyclicBComplexHom z).f 0).hom (word0 Polynomial.X) = 0 :=
  actual_zero_word0

example : headRead (((cyclicBComplexHom z).f 0).hom (word0 Polynomial.X)) = 0 := by
  rw [actual_zero_word0, map_zero]

example : headRead
    (((cyclicBComplexHom (NonUnitalAlgHom.id ℤ A)).f 0).hom (word0 Polynomial.X)) = 1 := by
  rw [cyclicBComplexHom_id]
  simpa using headRead_word0 (Polynomial.X : A)

private abbrev P := (leftUnitSBIPresentationFunctor ℤ).obj obj
private abbrev OS := (ConnesSBIPresentation.ordinaryShortComplexFunctor (ModuleCat ℤ)).obj P
private def ordinarySourceMap : OS ⟶ OS :=
  (ConnesSBIPresentation.ordinaryShortComplexFunctor (ModuleCat ℤ)).map
    ((leftUnitSBIPresentationFunctor ℤ).map z)
private def tensorSourceMap :=
  ((ChainComplex.coefficientShortComplexDiagramFunctor ℤ).map ordinarySourceMap).app Mobj

private theorem actual_zero_coefficient_word0 :
    (tensorSourceMap.τ₁.f 0).hom
      ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X) = 0 := by
  change TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A)
    ((cyclicBComplexHom z).f 0).hom
    ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X) = 0
  rw [TensorProduct.map_tmul, actual_zero_word0, TensorProduct.tmul_zero]

example : tensorRead ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X) = 1 := by
  rw [tensorRead_word0]
  norm_num

example : (Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X ≠ 0 := by
  intro h
  have hv := congrArg tensorRead h
  rw [tensorRead_word0] at hv
  norm_num at hv

example : tensorRead ((tensorSourceMap.τ₁.f 0).hom
    ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X)) = 0 := by
  rw [actual_zero_coefficient_word0, map_zero]

example : ((leftUnitSBIPresentationFunctor ℤ).map z).ordinaryMap =
    cyclicBComplexHom z := rfl

example :
    (leftUnitSBIDiagramFunctor ℤ).map z ≫
        (leftUnitTwoColumnDiagramComparison ℤ).hom.app obj =
      (leftUnitTwoColumnDiagramComparison ℤ).hom.app obj ≫
        (twoColumnSBIDiagramFunctor ℤ).map z :=
  (leftUnitTwoColumnDiagramComparison ℤ).hom.naturality z

example :
    (twoColumnSBIDiagramFunctor ℤ).map z ≫
        (leftUnitTwoColumnDiagramComparison ℤ).inv.app obj =
      (leftUnitTwoColumnDiagramComparison ℤ).inv.app obj ≫
        (leftUnitSBIDiagramFunctor ℤ).map z :=
  (leftUnitTwoColumnDiagramComparison ℤ).inv.naturality z

example : ((leftUnitSBIDiagramFunctor ℤ).obj obj).Exact :=
  cyclicBSBIDiagram_exact ℤ A obj.hasLeftUnit

example : ((twoColumnSBIDiagramFunctor ℤ).obj obj).Exact :=
  cyclicSBIDiagram_exact ℤ A

private abbrev T₁ := leftUnitOrdinaryCoefficientTriangleFunctor ℤ
private abbrev T₂ := leftUnitTwoColumnCoefficientTriangleFunctor ℤ
private abbrev e := leftUnitCoefficientTriangleComparison ℤ

example : T₁.map z ≫ e.hom.app obj = e.hom.app obj ≫ T₂.map z :=
  e.hom.naturality z

example : T₂.map z ≫ e.inv.app obj = e.inv.app obj ≫ T₁.map z :=
  e.inv.naturality z

example : (T₁.obj obj).map (𝟙 Mobj) = 𝟙 _ :=
  (T₁.obj obj).map_id Mobj

example : IsIso ((e.hom.app obj).app Mobj) := by infer_instance

example : IsIso ((e.inv.app obj).app Mobj) := by infer_instance

private abbrev WH := Triangle.homologyBoundaryWindowFunctor
  (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.up ℤ) 0) (-2) (-1) (by norm_num)
private abbrev W₁ := Functor.uncurry.obj T₁ ⋙ WH
private abbrev W₂ := Functor.uncurry.obj T₂ ⋙ WH
private abbrev ew := leftUnitCoefficientBoundaryWindowComparison ℤ (-2) (-1) (by norm_num)

example : W₁.map pairMap ≫ ew.hom.app pair = ew.hom.app pair ≫ W₂.map pairMap :=
  ew.hom.naturality pairMap

example : W₂.map pairMap ≫ ew.inv.app pair = ew.inv.app pair ≫ W₁.map pairMap :=
  ew.inv.naturality pairMap

example : IsIso (ComposableArrows.app' (ew.hom.app pair) 3) := by infer_instance

example : IsIso (ComposableArrows.app' (ew.inv.app pair) 0) := by infer_instance

example :
    (((ConnesSBIPresentation.ordinaryShortComplexComparison (ModuleCat ℤ)).app P).τ₃) =
      𝟙 P.shortComplex.X₃ :=
  ConnesSBIPresentation.ordinaryShortComplexComparison_τ₃ (ModuleCat ℤ) P

end ModuleCat.Algebra.Hochschild.LeftUnitCoefficientTriangleTests
