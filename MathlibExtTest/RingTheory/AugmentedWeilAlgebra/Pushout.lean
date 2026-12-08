/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout

/-!
The right infinitesimal is identified with the first of two left directions.
Before quotienting, the two representatives differ. An ordinary mediator into
the rank-two algebra reads the common direction and the separate left direction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.Pushout

private abbrev A : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 1
private abbrev B : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 2
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private def firstDirection : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun j ↦ if j = 0 then LinearMap.proj 0 else 0
private abbrev f : A ⟶ B := finiteSquareZeroMap ℚ firstDirection
private abbrev g : A ⟶ A := 𝟙 A
private abbrev P := pushoutWeil f g
private abbrev T := tensorProduct ℚ B A
private def epsilon : A.carrier := ULift.up (0, fun _ ↦ (1 : ℚ))
private def supplied : B.carrier := ULift.up (2, ![7, 9])
private def coords (z : B.carrier) : ℚ × ℚ × ℚ := (z.down.fst, z.down.snd 0, z.down.snd 1)

private theorem first_read : coords ((F.map f).hom epsilon) = (0, 1, 0) := by
  change (((F.map (finiteSquareZeroMap ℚ firstDirection)).hom epsilon).down.fst,
    ((F.map (finiteSquareZeroMap ℚ firstDirection)).hom epsilon).down.snd 0,
    ((F.map (finiteSquareZeroMap ℚ firstDirection)).hom epsilon).down.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map,
    firstDirection, LinearMap.pi_apply]
  rfl

private def leftRepresentative : T.carrier :=
  (F.map (f ≫ tensorProductIncludeLeft ℚ B A)).hom epsilon
private def rightRepresentative : T.carrier :=
  (F.map (g ≫ tensorProductIncludeRight ℚ B A)).hom epsilon
private def firstCoeff : B.carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj 0).comp ((TrivSqZeroExt.sndHom ℚ (Fin 2 → ℚ)).comp
    ULift.moduleEquiv.toLinearMap)
private def readLeft : T.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map firstCoeff A.augmentation.toLinearMap)
private theorem read_tmul (a : B.carrier) (b : A.carrier) :
    readLeft (a ⊗ₜ[ℚ] b) = firstCoeff a * A.augmentation b := by
  change (TensorProduct.lid ℚ ℚ)
    (TensorProduct.map firstCoeff A.augmentation.toLinearMap (a ⊗ₜ[ℚ] b)) = _
  calc
    _ = (TensorProduct.lid ℚ ℚ) (firstCoeff a ⊗ₜ[ℚ] A.augmentation b) :=
      congrArg (TensorProduct.lid ℚ ℚ)
        (TensorProduct.map_tmul firstCoeff A.augmentation.toLinearMap a b)
    _ = _ := (TensorProduct.lid_tmul (A.augmentation b) (firstCoeff a)).trans (smul_eq_mul ..)

example : readLeft leftRepresentative = 1 ∧ readLeft rightRepresentative = 0 := by
  let a : B.carrier := (F.map f).hom epsilon
  change readLeft (a ⊗ₜ[ℚ] (1 : A.carrier)) = 1 ∧
    readLeft ((1 : B.carrier) ⊗ₜ[ℚ] epsilon) = 0
  constructor
  · refine (read_tmul a 1).trans ?_
    rw [map_one, mul_one]
    exact congrArg (fun x : ℚ × ℚ × ℚ ↦ x.2.1) first_read
  · refine (read_tmul 1 epsilon).trans ?_
    change (0 : ℚ) * A.augmentation epsilon = 0
    exact zero_mul _

example : (F.map (pushoutWeilInl f g)).hom ((F.map f).hom epsilon) =
    (F.map (pushoutWeilInr f g)).hom epsilon :=
  DFunLike.congr_fun (congrArg (fun h : A ⟶ P ↦ (F.map h).hom)
    (pushoutWeilCocone f g).condition) epsilon

private def ordinaryCocone : PushoutCocone (F.map f) (F.map g) :=
  PushoutCocone.mk (𝟙 (F.obj B)) (F.map f) (by rw [F.map_id, Category.id_comp, Category.comp_id])
private abbrev ordinaryMediator : F.obj P ⟶ F.obj B :=
  (forgetToCommAlgCat_pushoutWeilIsColimit f g).desc ordinaryCocone

private abbrev ordinaryLeft : B.carrier →ₐ[ℚ] B.carrier := AlgHom.id ℚ B.carrier
private abbrev ordinaryRight : A.carrier →ₐ[ℚ] B.carrier := (F.map f).hom
private abbrev tensorLift : T.carrier →ₐ[ℚ] B.carrier :=
  Algebra.TensorProduct.lift ordinaryLeft ordinaryRight (fun _ _ ↦ Commute.all _ _)
private abbrev quotientMap := Ideal.Quotient.mkₐ ℚ (pushoutRelations f g)

private theorem literalQuotient_read
    (kills : ∀ a : T.carrier, a ∈ pushoutRelations f g → tensorLift a = 0) (z : T.carrier) :
    Ideal.Quotient.liftₐ (pushoutRelations f g) tensorLift kills (quotientMap z) = tensorLift z :=
  (Ideal.Quotient.liftₐ_apply (pushoutRelations f g) tensorLift kills (quotientMap z)).trans
    (Ideal.Quotient.lift_mk (pushoutRelations f g) (tensorLift : T.carrier →+* B.carrier) kills)

private theorem ordinaryMediator_mk (z : T.carrier) :
    ordinaryMediator.hom (quotientMap z) = tensorLift z := by
  have hc : ordinaryLeft.comp (F.map f).hom = ordinaryRight.comp (F.map g).hom :=
    congrArg CommAlgCat.Hom.hom ordinaryCocone.condition
  change quotientMediator f g ordinaryLeft ordinaryRight hc (quotientMap z) = tensorLift z
  unfold quotientMediator
  exact literalQuotient_read _ z

/-- The ordinary mediator sends the right representative to the actual first left direction. -/
example : coords (ordinaryMediator.hom ((F.map (pushoutWeilInr f g)).hom epsilon)) = (0, 1, 0) := by
  let z : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] epsilon
  change coords (ordinaryMediator.hom (quotientMap z)) = _
  have h : tensorLift z = ordinaryRight epsilon :=
    (Algebra.TensorProduct.lift_tmul ordinaryLeft ordinaryRight
      (fun _ _ ↦ Commute.all _ _) 1 epsilon).trans
      ((congrArg (fun a : B.carrier ↦ a * ordinaryRight epsilon)
        (map_one ordinaryLeft)).trans (one_mul _))
  exact (congrArg coords ((ordinaryMediator_mk z).trans h)).trans first_read

/-- The other left direction survives, independently of the relation on the first. -/
example :
    coords (ordinaryMediator.hom ((F.map (pushoutWeilInl f g)).hom supplied)) = (2, 7, 9) := by
  let z : T.carrier := supplied ⊗ₜ[ℚ] (1 : A.carrier)
  change coords (ordinaryMediator.hom (quotientMap z)) = _
  have h : tensorLift z = supplied :=
    (Algebra.TensorProduct.lift_tmul ordinaryLeft ordinaryRight
      (fun _ _ ↦ Commute.all _ _) supplied 1).trans
      ((congrArg (fun a : B.carrier ↦ supplied * a) (map_one ordinaryRight)).trans (mul_one _))
  exact (congrArg coords ((ordinaryMediator_mk z).trans h)).trans rfl

private local instance : HasPushout f g := ⟨⟨⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩⟩⟩
private local instance : PreservesColimit (span f g) F := forgetToCommAlgCat_preservesPushout f g

example : IsIso (pushoutComparison F f g) := inferInstance

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.Pushout
