/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
meta import Mathlib.Tactic.NormNum

/-!
The two maps from the rational dual numbers select different positions of the
square-zero directions. The tensor over the source identifies those nonzero
directions, and independent pure tensors read through both comparison maps.
-/

noncomputable section

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver

private abbrev W (n : ℕ) : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ n
private abbrev A := W 1
private abbrev B := W 2
private abbrev C := W 3
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private def direction (n : ℕ) (i : Fin n) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.pi fun j ↦ if j = i then LinearMap.proj 0 else 0
private abbrev f : A ⟶ B := finiteSquareZeroMap ℚ (direction 2 0)
private abbrev g : A ⟶ C := finiteSquareZeroMap ℚ (direction 3 1)
private abbrev fa : A.carrier →ₐ[ℚ] B.carrier := (F.map f).hom
private abbrev ga : A.carrier →ₐ[ℚ] C.carrier := (F.map g).hom
local instance : Algebra A.carrier B.carrier := fa.toRingHom.toAlgebra
local instance : Algebra A.carrier C.carrier := ga.toRingHom.toAlgebra
local instance : IsScalarTower ℚ A.carrier B.carrier := IsScalarTower.of_algHom fa
local instance : IsScalarTower ℚ A.carrier C.carrier := IsScalarTower.of_algHom ga

private abbrev T := tensorProduct ℚ B C
private abbrev P := pushoutWeil f g
private abbrev U := B.carrier ⊗[A.carrier] C.carrier
private abbrev q := Ideal.Quotient.mkₐ ℚ (pushoutRelations f g)
private abbrev compare : P.carrier ≃ₐ[ℚ] U := pushoutWeilTensorEquiv f g
private abbrev left : B.carrier →ₐ[ℚ] P.carrier := (F.map (pushoutWeilInl f g)).hom
private abbrev right : C.carrier →ₐ[ℚ] P.carrier := (F.map (pushoutWeilInr f g)).hom

private def epsilon : A.carrier := ULift.up (0, fun _ ↦ 1)
private theorem f_epsilon : fa epsilon = ULift.up (0, ![1, 0]) := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ (direction 2 0) epsilon).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> rfl

private theorem g_epsilon : ga epsilon = ULift.up (0, ![0, 1, 0]) := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ (direction 3 1) epsilon).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> rfl

private def leftDirection : B.carrier := ULift.up (0, ![1, 0])
private def rightDirection : C.carrier := ULift.up (0, ![0, 1, 0])

/-- The identified elements are the two original nonzero directions. -/
example : leftDirection ⊗ₜ[A.carrier] (1 : C.carrier) =
    (1 : B.carrier) ⊗ₜ[A.carrier] rightDirection := by
  have h : fa epsilon ⊗ₜ[A.carrier] (1 : C.carrier) =
      (1 : B.carrier) ⊗ₜ[A.carrier] ga epsilon :=
    (Algebra.TensorProduct.algebraMap_apply (S := A.carrier) epsilon).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' epsilon)
  exact (congrArg (fun b : B.carrier ↦ b ⊗ₜ[A.carrier] (1 : C.carrier)) f_epsilon).symm.trans
    (h.trans (congrArg (fun c : C.carrier ↦ (1 : B.carrier) ⊗ₜ[A.carrier] c) g_epsilon))

private def readDirections : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun j ↦ if j = 0 then LinearMap.proj 1 else LinearMap.proj 0
private abbrev readMap : C ⟶ B := finiteSquareZeroMap ℚ readDirections
private abbrev readAlg : C.carrier →ₐ[ℚ] B.carrier := (F.map readMap).hom
private theorem read_agrees : g ≫ readMap = f := by
  rw [← finiteSquareZeroMap_comp]
  congr 1
  ext x j
  fin_cases j <;> rfl
private theorem agree : (AlgHom.id ℚ B.carrier).comp fa = readAlg.comp ga :=
  congrArg (fun m : A ⟶ B ↦ (F.map m).hom) read_agrees.symm
private abbrev relativeReadRight : C.carrier →ₐ[A.carrier] B.carrier :=
  { readAlg.toRingHom with commutes' := fun a ↦ (DFunLike.congr_fun agree a).symm }
private abbrev relativeRead : U →ₐ[A.carrier] B.carrier :=
  Algebra.TensorProduct.lift (AlgHom.id A.carrier B.carrier) relativeReadRight
    (fun _ _ ↦ Commute.all _ _)
private abbrev quotientRead : P.carrier →ₐ[ℚ] B.carrier :=
  quotientMediator f g (AlgHom.id ℚ B.carrier) readAlg agree
private def coords (z : B.carrier) : ℚ × ℚ × ℚ := (z.down.fst, z.down.snd 0, z.down.snd 1)

private theorem evalQuotient {Z : Type} [CommRing Z] [Algebra ℚ Z]
    (l : B.carrier →ₐ[ℚ] Z) (r : C.carrier →ₐ[ℚ] Z)
    (h : l.comp fa = r.comp ga) (z : T.carrier) :
    quotientMediator f g l r h (q z) = tensorMediator l r z := by
  have eval (m : T.carrier →ₐ[ℚ] Z)
      (kills : ∀ a : T.carrier, a ∈ pushoutRelations f g → m a = 0) :
      Ideal.Quotient.liftₐ (pushoutRelations f g) m kills (q z) = m z :=
    (Ideal.Quotient.liftₐ_apply (pushoutRelations f g) m kills (q z)).trans
      (Ideal.Quotient.lift_mk (pushoutRelations f g) (m : T.carrier →+* Z) kills)
  unfold quotientMediator
  exact eval _ _

private abbrev relativeInl : B.carrier →ₐ[ℚ] U := Algebra.TensorProduct.includeLeft
private abbrev relativeInr : C.carrier →ₐ[ℚ] U :=
  (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] U).restrictScalars ℚ
private theorem relativeAgree : relativeInl.comp fa = relativeInr.comp ga := by
  apply AlgHom.ext
  intro a
  change fa a ⊗ₜ[A.carrier] (1 : C.carrier) = (1 : B.carrier) ⊗ₜ[A.carrier] ga a
  exact (Algebra.TensorProduct.algebraMap_apply (S := A.carrier) a).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' a)

private theorem forwardTensor (x : B.carrier) (y : C.carrier) :
    compare (q (x ⊗ₜ[ℚ] y)) = x ⊗ₜ[A.carrier] y := by
  change quotientMediator f g relativeInl relativeInr relativeAgree (q (x ⊗ₜ[ℚ] y)) = _
  refine (evalQuotient _ _ relativeAgree _).trans ?_
  refine (Algebra.TensorProduct.lift_tmul relativeInl relativeInr
    (fun _ _ ↦ Commute.all _ _) x y).trans ?_
  change ((x ⊗ₜ[A.carrier] (1 : C.carrier)) * ((1 : B.carrier) ⊗ₜ[A.carrier] y)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem inverseTensor (x : B.carrier) (y : C.carrier) :
    compare.symm (x ⊗ₜ[A.carrier] y) = q (x ⊗ₜ[ℚ] y) := by
  have h : compare.symm (x ⊗ₜ[A.carrier] y) = left x * right y := rfl
  let a : T.carrier := x ⊗ₜ[ℚ] (1 : C.carrier)
  let b : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] y
  change _ = q a * q b at h
  have hab : a * b = x ⊗ₜ[ℚ] y := by
    change ((x ⊗ₜ[ℚ] (1 : C.carrier)) * ((1 : B.carrier) ⊗ₜ[ℚ] y)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact h.trans ((map_mul q a b).symm.trans (congrArg q hab))

private theorem read_value (z : C.carrier) : readAlg z =
    ULift.up (z.down.fst, ![z.down.snd 1, z.down.snd 0]) := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ readDirections z).trans ?_
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_map]
    rfl
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> rfl

private theorem coords_mul (z t : B.carrier) :
    coords (z * t) = (z.down.fst * t.down.fst,
      z.down.fst * t.down.snd 0 + t.down.fst * z.down.snd 0,
      z.down.fst * t.down.snd 1 + t.down.fst * z.down.snd 1) := by
  change ((z.down * t.down).fst, (z.down * t.down).snd 0,
    (z.down * t.down).snd 1) = _
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private def x : B.carrier := ULift.up (2, ![3, 7])
private def y : C.carrier := ULift.up (4, ![5, 11, 29])
private def a : B.carrier := ULift.up (5, ![19, 23])
private def b : C.carrier := ULift.up (-3, ![13, 17, 31])

example : coords (relativeRead (compare (q (x ⊗ₜ[ℚ] y)))) = (8, 34, 38) := by
  have h := Algebra.TensorProduct.lift_tmul (AlgHom.id A.carrier B.carrier) relativeReadRight
    (fun _ _ ↦ Commute.all _ _) x y
  refine (congrArg coords ((congrArg relativeRead (forwardTensor x y)).trans h)).trans ?_
  let image : B.carrier := ULift.up (4, ![11, 5])
  have hread : relativeReadRight y = image := read_value y
  change coords (x * relativeReadRight y) = _
  refine (congrArg (fun t : B.carrier ↦ coords (x * t)) hread).trans
    ((coords_mul x image).trans ?_)
  change ((2 : ℚ) * 4, 2 * 11 + 4 * 3, 2 * 5 + 4 * 7) = _
  norm_num

example : coords (quotientRead (compare.symm (a ⊗ₜ[A.carrier] b))) = (-15, 28, -4) := by
  have h := Algebra.TensorProduct.lift_tmul (AlgHom.id ℚ B.carrier) readAlg
    (fun _ _ ↦ Commute.all _ _) a b
  refine (congrArg coords ((congrArg quotientRead (inverseTensor a b)).trans
    ((evalQuotient _ _ agree (a ⊗ₜ[ℚ] b)).trans h))).trans ?_
  let image : B.carrier := ULift.up (-3, ![17, 13])
  have hread : readAlg b = image := read_value b
  change coords (a * readAlg b) = _
  refine (congrArg (fun t : B.carrier ↦ coords (a * t)) hread).trans
    ((coords_mul a image).trans ?_)
  change ((5 : ℚ) * (-3), 5 * 17 + (-3) * 19, 5 * 13 + (-3) * 23) = _
  norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
