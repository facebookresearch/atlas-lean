/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality.Raw
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A raw form square across independent algebra and coefficient universes

The ground ring ZMod 6 and source polynomial algebra live in Type 0.
The target algebra is ULift.{1} of that polynomial algebra, and its
coefficient module is ULift.{2}. The coefficient map multiplies by two.
The actual form-projection square sends the X-word to a form whose
inverse-lift and polynomial-derivative readback is the nonzero constant two.
-/

noncomputable section
open scoped TensorProduct
open ModuleCat.Algebra.Hochschild.Symmetric
namespace DifferentialFormAlgebraIndependentWorldTests

private abbrev k := ZMod 6
private abbrev A := Polynomial k
private abbrev B := ULift.{1} A
private abbrev N := ULift.{2} A

private instance groundModule : Module (ZMod 6) (ULift.{2} (Polynomial (ZMod 6))) :=
  inferInstanceAs (Module (ZMod 6) (ULift.{2} (Polynomial (ZMod 6))))

private instance targetModule :
    Module (ULift.{1} (Polynomial (ZMod 6))) (ULift.{2} (Polynomial (ZMod 6))) :=
  Module.compHom N (ULift.ringEquiv : B ≃+* A).toRingHom

private def targetSmulCommClass :
    letI : Module k N := groundModule
    letI : Module B N := targetModule
    SMulCommClass k B N := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  refine ⟨?_⟩
  intro r b n
  apply ULift.ext
  change r • (b.down * n.down) = b.down * (r • n.down)
  simp only [Algebra.smul_def]
  ring

private def targetScalarTower :
    letI : Module k N := groundModule
    letI : Module B N := targetModule
    IsScalarTower k B N := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  refine ⟨?_⟩
  intro r b n
  apply ULift.ext
  change (r • b.down) * n.down = r • (b.down * n.down)
  simp only [Algebra.smul_def, mul_assoc]

attribute [local instance] groundModule targetModule targetSmulCommClass targetScalarTower

private def g : A →ₐ[k] B := (ULift.algEquiv : B ≃ₐ[k] A).symm.toAlgHom
private def h : B →ₐ[k] A := (ULift.algEquiv : B ≃ₐ[k] A).toAlgHom

private def f : A →ₗ[k] N where
  toFun a := ULift.up ((2 : A) * a)
  map_add' a b := by simp only [mul_add]; rfl
  map_smul' r a := by
    apply ULift.ext
    change (2 : A) * (r • a) = r • ((2 : A) * a)
    simp only [Algebra.smul_def]
    ring

private def back : N →ₗ[k] A :=
  (ULift.moduleEquiv : N ≃ₗ[k] A).toLinearMap

private lemma compatible (a m : A) : f (a • m) = g a • f m := by
  apply ULift.ext
  change (2 : A) * (a * m) = a * ((2 : A) * m)
  ring

private lemma backCompatible (b : B) (n : N) :
    back (b • n) = h b • back n := rfl

private lemma h_g (a : A) : h (g a) = a :=
  (ULift.algEquiv : B ≃ₐ[k] A).apply_symm_apply a

private lemma back_f_one : back (f (1 : A)) = (2 : A) := by
  change (2 : A) * 1 = 2
  exact mul_one _

private def baseRead : A ⊗[A] (⋀[A]^1 (KaehlerDifferential k A)) →ₗ[A] A :=
  (Polynomial.mkDerivation k (1 : A)).liftKaehlerDifferential.comp
    ((exteriorPower.oneEquiv A (KaehlerDifferential k A)).toLinearMap.comp
      (TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential k A))).toLinearMap)

private lemma baseRead_word (m a : A) :
    baseRead (m ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D k A a)) =
    m * Polynomial.mkDerivation k (1 : A) a := by
  change (Polynomial.mkDerivation k (1 : A)).liftKaehlerDifferential
    ((exteriorPower.oneEquiv A (KaehlerDifferential k A)).toLinearMap
      ((TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential k A))).toLinearMap
        (m ⊗ₜ[A] exteriorPower.ιMulti A 1
          (fun _ : Fin 1 => KaehlerDifferential.D k A a)))) = _
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    exteriorPower.oneEquiv_ιMulti, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul]

private def read :
    letI : Module k N := groundModule
    letI : Module B N := targetModule
    letI : SMulCommClass k B N := targetSmulCommClass
    letI : IsScalarTower k B N := targetScalarTower
    N ⊗[B] (⋀[B]^1 (KaehlerDifferential k B)) →ₗ[k] A := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  exact (baseRead.restrictScalars k).comp
    (coefficientFormAlgebraLinearMap h back backCompatible 1)

private abbrev word : A ⊗[k] TensorPower k 1 A :=
  (1 : A) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (Polynomial.X : A))

private def forwardImage :
    letI : Module k N := groundModule
    letI : Module B N := targetModule
    letI : SMulCommClass k B N := targetSmulCommClass
    letI : IsScalarTower k B N := targetScalarTower
    N ⊗[B] (⋀[B]^1 (KaehlerDifferential k B)) := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  exact coefficientFormAlgebraLinearMap g f compatible 1
    (coefficientFormProjection k A A 1 word)

private def image :
    letI : Module k N := groundModule
    letI : Module B N := targetModule
    letI : SMulCommClass k B N := targetSmulCommClass
    letI : IsScalarTower k B N := targetScalarTower
    N ⊗[B] (⋀[B]^1 (KaehlerDifferential k B)) := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  exact coefficientFormProjection k B N 1
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f 1 word)

private lemma square : forwardImage = image := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  simpa only [LinearMap.comp_apply] using
    LinearMap.congr_fun (coefficientFormProjection_algebra g f compatible 1) word

private lemma read_forward : read forwardImage = (2 : A) := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  change baseRead
    (coefficientFormAlgebraLinearMap h back backCompatible 1
      (coefficientFormAlgebraLinearMap g f compatible 1
        (coefficientFormProjection k A A 1 word))) = _
  rw [word, coefficientFormProjection_tprod,
    coefficientFormAlgebraLinearMap_differentialWord,
    coefficientFormAlgebraLinearMap_differentialWord, h_g, back_f_one,
    baseRead_word, Polynomial.mkDerivation_X, mul_one]

example :
    read forwardImage = (2 : A) ∧ read image = (2 : A) ∧ image ≠ 0 := by
  letI : Module k N := groundModule
  letI : Module B N := targetModule
  letI : SMulCommClass k B N := targetSmulCommClass
  letI : IsScalarTower k B N := targetScalarTower
  have hv : read image = (2 : A) := by
    rw [← square]
    exact read_forward
  refine ⟨read_forward, hv, ?_⟩
  intro hz
  have bad := congrArg read hz
  simp only [hv, map_zero] at bad
  have hc := congrArg (fun a : A => a.coeff 0) bad
  norm_num at hc

end DifferentialFormAlgebraIndependentWorldTests
