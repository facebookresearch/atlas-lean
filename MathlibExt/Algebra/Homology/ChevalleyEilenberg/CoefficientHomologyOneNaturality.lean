/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneInputMaps

/-!
# Native coefficient-chain naturality of the H₁ presentation

For coefficients in a common category universe, the map earned from
the tensor presentation is exactly the native homology map of the
existing coefficient chain map. Thus the action-kernel representative
and relation quotient describe the actual categorical homology map.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
local notation "C" => coefficientComplex R L M
local notation "D" => coefficientComplex R L N

/-- The actual degree-one coefficient chain map agrees with the tensor input map. -/
theorem oneEquiv_complexMap (f : M →ₗ⁅R,L⁆ N) (p : C.X 1) :
    oneEquiv R L N ((coefficientComplexMap R L M f).f 1 p) =
      tensorInputMap R (LieHom.id : L →ₗ⁅R⁆ L) f.toLinearMap (oneEquiv R L M p) := by
  obtain ⟨t, rfl⟩ := (oneEquiv R L M).symm.surjective p
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
      rw [oneEquiv_symm_tmul, coefficientComplexMap_f_tmul,
        oneEquiv_generator_tmul, oneEquiv_generator_tmul]
      rfl
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- Native cycles maps preserve the actual action-kernel coordinates. -/
theorem cyclesEquiv_naturality (f : M →ₗ⁅R,L⁆ N) (z : C.cycles 1) :
    inputCycleMap R (LieHom.id : L →ₗ⁅R⁆ L) f.toLinearMap
      (fun x m => f.map_lie x m) (cyclesEquiv R L M z) =
      cyclesEquiv R L N
        (HomologicalComplex.cyclesMap (coefficientComplexMap R L M f) 1 z) := by
  apply Subtype.ext
  change tensorInputMap R (LieHom.id : L →ₗ⁅R⁆ L) f.toLinearMap
    (oneEquiv R L M (C.iCycles 1 z)) =
      oneEquiv R L N (D.iCycles 1
        (HomologicalComplex.cyclesMap (coefficientComplexMap R L M f) 1 z))
  rw [← oneEquiv_complexMap]
  exact congrArg (oneEquiv R L N)
    (congrArg (fun g => g z)
      (HomologicalComplex.cyclesMap_i (coefficientComplexMap R L M f) 1)).symm

/-- Native coefficient homology maps act on the actual tensor-cycle class representatives. -/
theorem classMap_naturality (f : M →ₗ⁅R,L⁆ N) (p : TensorCycles R L M) :
    HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1 (classMap R L M p) =
      classMap R L N (inputCycleMap R (LieHom.id : L →ₗ⁅R⁆ L) f.toLinearMap
        (fun x m => f.map_lie x m) p) := by
  have h := cyclesEquiv_naturality R L f ((cyclesEquiv R L M).symm p)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]
  change HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1
    (C.homologyπ 1 ((cyclesEquiv R L M).symm p)) =
      D.homologyπ 1 ((cyclesEquiv R L N).symm (cyclesEquiv R L N
        (HomologicalComplex.cyclesMap (coefficientComplexMap R L M f) 1
          ((cyclesEquiv R L M).symm p))))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun g => g ((cyclesEquiv R L M).symm p))
    (HomologicalComplex.homologyπ_naturality (coefficientComplexMap R L M f) 1)

/-- The presentation-earned coefficient map is the actual native coefficient homology map. -/
theorem inputHomologyMap_eq_native (f : M →ₗ⁅R,L⁆ N) :
    inputHomologyMap R (LieHom.id : L →ₗ⁅R⁆ L) f.toLinearMap
      (fun x m => f.map_lie x m) =
        (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1).hom := by
  apply homology_ext
  intro p
  rw [inputHomologyMap_classMap, classMap_naturality]

end ChevalleyEilenberg.CoefficientHomologyOne
