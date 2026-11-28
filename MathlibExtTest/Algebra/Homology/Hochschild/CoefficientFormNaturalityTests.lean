/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormProjectionSurjective
import MathlibExt.Algebra.Homology.Hochschild.SymmetricNaturality
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Lifted coefficient substitution and nonzero form preimages

Over R = ZMod 6, substitution X↦X² sends the coefficient 2X to 2X².
Its lifted coefficient map has source carrier Type 1 and target carrier Type 2.
The coefficient form 1⊗dX is nonzero and has a nonzero preimage under the
actual degree-one Hochschild word projection, without an added flatness assumption.
-/

noncomputable section
open scoped TensorProduct

namespace CoefficientFormNaturalityTests

private abbrev R := ZMod 6
private abbrev A := MvPolynomial (Fin 1) R
private abbrev V := ULift.{1} A
private abbrev W := ULift.{2} A
private abbrev Ω := KaehlerDifferential R A

private def square : A →ₐ[R] A :=
  MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X (0 : Fin 1) : A) ^ 2)

private def coeff : V →ₗ[R] W :=
  ModuleCat.Algebra.Hochschild.Symmetric.regularCoefficientMap square.toNonUnitalAlgHom

example : (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)))
    ((coeff (ULift.up ((2 : A) * MvPolynomial.X (0 : Fin 1)) : V)).down) = 2 := by
  change (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)))
    (square ((2 : A) * MvPolynomial.X (0 : Fin 1))) = 2
  rw [map_mul]
  simp [square]

private def form : W ⊗[A] (⋀[A]^1 Ω) :=
  (ULift.up (1 : A) : W) ⊗ₜ[A] exteriorPower.ιMulti A 1
    (fun _ : Fin 1 => KaehlerDifferential.D R A (MvPolynomial.X (0 : Fin 1)))

private def readForm : (W ⊗[A] (⋀[A]^1 Ω)) →ₗ[R] R :=
  (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R))).toLinearMap.comp
    (((MvPolynomial.pderiv (0 : Fin 1)).liftKaehlerDifferential.restrictScalars R).comp
      (((exteriorPower.oneEquiv A Ω).toLinearMap.restrictScalars R).comp
        (((TensorProduct.lid A (⋀[A]^1 Ω)).toLinearMap.restrictScalars R).comp
          ((TensorProduct.map (ULift.moduleEquiv : W ≃ₗ[A] A).toLinearMap
            LinearMap.id).restrictScalars R))))

private theorem read_form : readForm form = 1 := by
  change (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)))
    ((MvPolynomial.pderiv (0 : Fin 1)).liftKaehlerDifferential
      (exteriorPower.oneEquiv A Ω
        (TensorProduct.lid A (⋀[A]^1 Ω)
          (TensorProduct.map (ULift.moduleEquiv : W ≃ₗ[A] A).toLinearMap
            LinearMap.id ((ULift.up (1 : A) : W) ⊗ₜ[A]
              exteriorPower.ιMulti A 1 (fun _ : Fin 1 =>
                KaehlerDifferential.D R A (MvPolynomial.X (0 : Fin 1)))))))) = 1
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change (MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)))
    ((MvPolynomial.pderiv (0 : Fin 1)).liftKaehlerDifferential
      (exteriorPower.oneEquiv A Ω
        (TensorProduct.lid A (⋀[A]^1 Ω) ((1 : A) ⊗ₜ[A]
          exteriorPower.ιMulti A 1 (fun _ : Fin 1 =>
            KaehlerDifferential.D R A (MvPolynomial.X (0 : Fin 1))))))) = 1
  rw [TensorProduct.lid_tmul, one_smul, exteriorPower.oneEquiv_ιMulti,
    Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X_self, map_one]

example : ∃ u : W ⊗[R] TensorPower R 1 A,
    ModuleCat.Algebra.Hochschild.Symmetric.coefficientFormProjection R A W 1 u = form ∧
      u ≠ 0 := by
  obtain ⟨u, hu⟩ :=
    ModuleCat.Algebra.Hochschild.Symmetric.coefficientFormProjection_surjective R A W 1 form
  refine ⟨u, hu, ?_⟩
  intro h
  rw [h, map_zero] at hu
  have e : (0 : R) = 1 := by
    simpa only [map_zero, read_form] using congrArg readForm hu
  exact (by decide : (0 : ZMod 6) ≠ 1) e

end CoefficientFormNaturalityTests
