/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Rep.ResTensor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.NatInt
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.FinCases

/-!
# Restriction and ordered native tensor coordinates

A proper group inclusion restricts nonzero integer coefficient representations. Its monoidal
unit and tensor comparison retain their actual coordinates. A leading scalar three and a
coefficient map multiplication by two give detector value twelve in the native two-factor
power. The two coordinate basis tensors are distinct, and ordered FinSnoc naturality uses
different first- and last-coordinate projections.

Restriction is also tested for monoids in independent universes and for the proper inclusion
of multiplicative natural-number monoids, using nonzero ordered rank-two coefficient tensors.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace ResTensorTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private def inclusion : C →* G where
  toFun x := (x, 1)
  map_one' := rfl
  map_mul' _ _ := rfl
private abbrev V := Fin 2 → ℤ
private abbrev A : Rep ℤ G := Rep.trivial ℤ G V
private abbrev B : Rep ℤ C := Rep.trivial ℤ C V
private def v (i : Fin 2) : V := Pi.single i (1 : ℤ)
private def two (x y : V) : Fin 2 → V := Fin.cases x (fun _ : Fin 1 => y)
private def coord (i : Fin 2) : V →ₗ[ℤ] ℤ := LinearMap.proj i
private abbrev double : Rep.res inclusion A ⟶ B :=
  Rep.ofHom ⟨(2 : ℤ) • LinearMap.id, fun _ => rfl⟩

private lemma positiveTwo (X : Rep ℤ G) (r : ℤ) (a b : X) :
    Rep.tensorPowObjPositiveCarrierEquiv X 1 ((r ⊗ₜ[ℤ] a) ⊗ₜ[ℤ] b) =
      PiTensorProduct.tprod ℤ (Fin.cases (r • a) (fun _ : Fin 1 => b)) := by
  let e := PiTensorProduct.finSnocEquiv ℤ 1 (fun _ : Fin 2 => X.V)
  calc
    _ = e.symm (Rep.tensorPowObjPositiveCarrierEquiv X 0 (r ⊗ₜ[ℤ] a) ⊗ₜ[ℤ] b) :=
      Rep.tensorPowObjPositiveCarrierEquiv_succ_tmul X 0 (r ⊗ₜ[ℤ] a) b
    _ = e.symm (PiTensorProduct.tprod ℤ (fun _ : Fin 1 => r • a) ⊗ₜ[ℤ] b) :=
      by
        have hzero := Rep.tensorPowObjPositiveCarrierEquiv_zero_tmul X r a
        change Rep.tensorPowObjPositiveCarrierEquiv X 0 (r ⊗ₜ[ℤ] a) =
          PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X.hV2.smul r a) at hzero
        rw [int_smul_eq_zsmul X.hV2 r a] at hzero
        exact congrArg (fun z : (⨂[ℤ] _ : Fin 1, X.V) => e.symm (z ⊗ₜ[ℤ] b)) hzero
    _ = _ := by
      apply e.symm_apply_eq.mpr
      rw [PiTensorProduct.finSnocEquiv_tprod]
      have h :
          (fun j : Fin 1 =>
            (Fin.cases (r • a) (fun _ : Fin 1 => b) : Fin 2 → X) j.castSucc) =
          (fun _ : Fin 1 => r • a) := by
        funext j
        fin_cases j
        rfl
      rw [h]
      rfl

private def detector : (⨂[ℤ] _ : Fin 2, V) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    ((TensorProduct.map (coord 0) (coord 1)).comp
      ((TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => V) 0)
        (LinearEquiv.refl ℤ V)).toLinearMap.comp
          (PiTensorProduct.finSnocEquiv ℤ 1 (fun _ : Fin 2 => V)).toLinearMap))

private lemma detector_tprod (x y : V) :
    detector (PiTensorProduct.tprod ℤ (two x y)) = x 0 * y 1 := by
  change (TensorProduct.lid ℤ ℤ)
      (TensorProduct.map (coord 0) (coord 1)
        (TensorProduct.congr
          (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => V) 0)
          (LinearEquiv.refl ℤ V)
          (PiTensorProduct.finSnocEquiv ℤ 1 (fun _ : Fin 2 => V)
            (PiTensorProduct.tprod ℤ (two x y))))) = _
  rw [PiTensorProduct.finSnocEquiv_tprod, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

example : (Rep.resFunctor (k := ℤ) inclusion).Monoidal := inferInstance

example :
    ((Functor.LaxMonoidal.ε (Rep.resFunctor (k := ℤ) inclusion)).hom (3 : ℤ) : ℤ) =
      (3 : ℤ) := rfl

example : (Functor.LaxMonoidal.μ (Rep.resFunctor (k := ℤ) inclusion) A A).hom
    (v 0 ⊗ₜ[ℤ] v 1) = v 0 ⊗ₜ[ℤ] v 1 := rfl

example : (TensorPower.leadingUnitEquiv (R := ℤ) V).symm ((3 : ℤ) ⊗ₜ[ℤ] v 0) =
    PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (3 : ℤ) • v 0) :=
  Rep.tensorPowObjPositiveCarrierEquiv_zero_tmul A 3 (v 0)

example : Rep.tensorPowObjPositiveCarrierEquiv A 1 (((3 : ℤ) ⊗ₜ[ℤ] v 0) ⊗ₜ[ℤ] v 1) =
    PiTensorProduct.tprod ℤ (two ((3 : ℤ) • v 0) (v 1)) := positiveTwo A 3 (v 0) (v 1)

example : PiTensorProduct.tprod ℤ (two (v 0) (v 1)) ≠
    PiTensorProduct.tprod ℤ (two (v 1) (v 0)) := by
  intro h
  have he := congrArg detector h
  rw [detector_tprod, detector_tprod] at he
  norm_num [v] at he

example : detector (Rep.tensorPowObjPositiveCarrierEquiv B 1
    ((Rep.resTensorPowMapSucc inclusion double 1).hom
      (((3 : ℤ) ⊗ₜ[ℤ] v 0) ⊗ₜ[ℤ] v 1))) = (12 : ℤ) := by
  let x : Rep.res inclusion (TensorPower.tensorPowObj A 2) :=
    ((3 : ℤ) ⊗ₜ[ℤ] v 0) ⊗ₜ[ℤ] v 1
  let f : ∀ _ : Fin 2, V →ₗ[ℤ] V := fun _ => double.hom.toLinearMap
  calc
    _ = detector (PiTensorProduct.map f (Rep.tensorPowObjPositiveCarrierEquiv A 1 x)) :=
      congrArg detector
        (Rep.tensorPowObjPositiveCarrierEquiv_resTensorPowMapSucc inclusion double 1 x)
    _ = detector (PiTensorProduct.map f
        (PiTensorProduct.tprod ℤ (two ((3 : ℤ) • v 0) (v 1)))) :=
      congrArg (fun z : (⨂[ℤ] _ : Fin 2, V) => detector (PiTensorProduct.map f z))
        (positiveTwo A 3 (v 0) (v 1))
    _ = detector (PiTensorProduct.tprod ℤ
        (fun i => f i (two ((3 : ℤ) • v 0) (v 1) i))) :=
      congrArg detector (PiTensorProduct.map_tprod f (two ((3 : ℤ) • v 0) (v 1)))
    _ = 12 := by
      have h : (fun i => f i (two ((3 : ℤ) • v 0) (v 1) i)) =
          two ((2 : ℤ) • ((3 : ℤ) • v 0)) ((2 : ℤ) • v 1) := by
        funext i
        fin_cases i <;> rfl
      rw [h, detector_tprod]
      norm_num [v]

example : PiTensorProduct.finSnocEquiv ℤ 1 (fun _ : Fin 2 => ℤ)
      (PiTensorProduct.map coord (PiTensorProduct.tprod ℤ (two (v 0) (v 1)))) =
    TensorProduct.map (PiTensorProduct.map (fun j : Fin 1 => coord j.castSucc))
      (coord (Fin.last 1))
      (PiTensorProduct.finSnocEquiv ℤ 1 (fun _ : Fin 2 => V)
        (PiTensorProduct.tprod ℤ (two (v 0) (v 1)))) :=
  LinearMap.congr_fun
    (PiTensorProduct.finSnocEquiv_naturality ℤ 1 (fun _ : Fin 2 => V)
      (fun _ : Fin 2 => ℤ) coord) (PiTensorProduct.tprod ℤ (two (v 0) (v 1)))

universe u v w

example {k : Type u} [CommRing k] {P : Type v} {Q : Type w}
    [Monoid P] [Monoid Q] (f : Q →* P) :
    (Rep.resFunctor (k := k) f : Rep.{u} k P ⥤ Rep.{u} k Q).Monoidal :=
  inferInstance

private def natInclusion : ℕ →* (ℕ × ℕ) where
  toFun x := (x, 1)
  map_one' := rfl
  map_mul' _ _ := rfl
private abbrev ANat : Rep ℤ (ℕ × ℕ) := Rep.trivial ℤ (ℕ × ℕ) V
private abbrev BNat : Rep ℤ ℕ := Rep.trivial ℤ ℕ V
private abbrev doubleNat : Rep.res natInclusion ANat ⟶ BNat :=
  Rep.ofHom ⟨(2 : ℤ) • LinearMap.id, fun _ => rfl⟩

example : (Rep.resTensorPowMapSucc natInclusion doubleNat 1).hom
      (((3 : ℤ) ⊗ₜ[ℤ] v 0) ⊗ₜ[ℤ] v 1) =
    (((3 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • v 0)) ⊗ₜ[ℤ] ((2 : ℤ) • v 1)) := by
  calc
    _ = (Rep.resTensorPowMapSucc natInclusion doubleNat 0).hom
        ((3 : ℤ) ⊗ₜ[ℤ] v 0) ⊗ₜ[ℤ] doubleNat.hom (v 1) :=
      Rep.resTensorPowMapSucc_succ_tmul natInclusion doubleNat 0
        ((3 : ℤ) ⊗ₜ[ℤ] v 0) (v 1)
    _ = (((3 : ℤ) ⊗ₜ[ℤ] doubleNat.hom (v 0)) ⊗ₜ[ℤ] doubleNat.hom (v 1)) := by
      rw [Rep.resTensorPowMapSucc_zero_tmul]
    _ = _ := rfl

end ResTensorTests
