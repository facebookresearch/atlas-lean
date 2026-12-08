/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieComplexMap
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroInputMaps
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneInputMaps

/-!
# Low-degree coefficient homology maps under Lie morphisms

The chain map induced by equivariant Lie and coefficient maps commutes with degree-zero and
degree-one coordinates, cycle inclusions and homology projections. Its H₀ and H₁ maps agree with
the maps on coefficient coinvariants and tensor-cycle presentations. These comparisons identify
low-degree functoriality with the homology maps induced by the coefficient chain map.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
variable {M N : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
variable (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
variable (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
local notation "CM" => coefficientComplex R L M
local notation "CN" => coefficientComplex R L' N

/-- The degree-zero coordinates commute with the Lie and coefficient chain map. -/
theorem zeroEquiv_naturality (p : CM.X 0) :
    CoefficientHomologyZero.zeroEquiv R L' N ((complexMap R f g h).f 0 p) =
      g (CoefficientHomologyZero.zeroEquiv R L M p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
      have ha := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f.toLinearMap) a
      change exteriorPower.zeroEquiv R L' (exteriorPower.map 0 f.toLinearMap a) =
        exteriorPower.zeroEquiv R L a at ha
      simp only [complexMap_f, degreeMap_tmul, CoefficientHomologyZero.zeroEquiv,
        LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, TensorProduct.lid_tmul,
        ha, map_smul]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The degree-zero class projections commute with the induced homology map. -/
@[reassoc] theorem zeroProjection_naturality :
    CoefficientHomologyZero.projection R L M ≫ HomologicalComplex.homologyMap (complexMap R f g h) 0 =
      (complexMap R f g h).f 0 ≫ CoefficientHomologyZero.projection R L' N := by
  letI : IsIso (CM.iCycles 0) := CM.isIso_iCycles 0 0 rfl
    (CoefficientHomologyZero.d_zero_zero R L M)
  apply (cancel_epi (CM.iCycles 0)).mp
  rw [CoefficientHomologyZero.iCycles_projection_assoc, HomologicalComplex.homologyπ_naturality,
    ← HomologicalComplex.cyclesMap_i_assoc, CoefficientHomologyZero.iCycles_projection]

/-- The induced H₀ map applies the coefficient map to coefficient representatives. -/
@[simp] theorem classOf_zero_naturality (m : M) :
    HomologicalComplex.homologyMap (complexMap R f g h) 0
      (CoefficientHomologyZero.classOf R L M m) = CoefficientHomologyZero.classOf R L' N (g m) := by
  have hp := congrArg (fun φ => φ ((CoefficientHomologyZero.zeroEquiv R L M).symm m))
    (zeroProjection_naturality R f g h)
  have hx : (complexMap R f g h).f 0 ((CoefficientHomologyZero.zeroEquiv R L M).symm m) =
      (CoefficientHomologyZero.zeroEquiv R L' N).symm (g m) := by
    apply (CoefficientHomologyZero.zeroEquiv R L' N).injective
    rw [zeroEquiv_naturality, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simpa only [CoefficientHomologyZero.classOf, CoefficientHomologyZero.classMap,
    LinearMap.comp_apply, hx] using hp

/-- The coinvariant input map agrees with the homology map induced by the coefficient chain map. -/
theorem inputMap_zero_eq_native :
    CoefficientHomologyZero.inputMap R f g h =
      (HomologicalComplex.homologyMap (complexMap R f g h) 0).hom := by
  apply CoefficientHomologyZero.homology_ext
  intro m
  rw [CoefficientHomologyZero.inputMap_classOf, classOf_zero_naturality]

/-- The degree-one coordinates commute with the Lie and coefficient tensor map. -/
theorem oneEquiv_naturality (p : CM.X 1) :
    CoefficientHomologyOne.oneEquiv R L' N ((complexMap R f g h).f 1 p) =
      CoefficientHomologyOne.tensorInputMap R f g (CoefficientHomologyOne.oneEquiv R L M p) := by
  obtain ⟨t, rfl⟩ := (CoefficientHomologyOne.oneEquiv R L M).symm.surjective p
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x m =>
      rw [CoefficientHomologyOne.oneEquiv_symm_tmul]
      rw [HomologyOne.generator_eq_ιMulti, complexMap_f_ιMulti_tmul,
        CoefficientHomologyOne.oneEquiv_ιMulti_tmul]
      rw [CoefficientHomologyOne.oneEquiv_ιMulti_tmul]
      rfl
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The cycle map commutes with the degree-one action-kernel coordinates. -/
theorem oneCycles_naturality (z : CM.cycles 1) :
    CoefficientHomologyOne.inputCycleMap R f g h (CoefficientHomologyOne.cyclesEquiv R L M z) =
      CoefficientHomologyOne.cyclesEquiv R L' N (HomologicalComplex.cyclesMap (complexMap R f g h) 1 z) := by
  apply Subtype.ext
  change CoefficientHomologyOne.tensorInputMap R f g
    (CoefficientHomologyOne.oneEquiv R L M (CM.iCycles 1 z)) =
      CoefficientHomologyOne.oneEquiv R L' N
        (CN.iCycles 1 (HomologicalComplex.cyclesMap (complexMap R f g h) 1 z))
  rw [← oneEquiv_naturality]
  exact congrArg (CoefficientHomologyOne.oneEquiv R L' N)
    (congrArg (fun φ => φ z) (HomologicalComplex.cyclesMap_i (complexMap R f g h) 1)).symm

/-- The induced H₁ map transports action-kernel classes by the Lie and coefficient maps. -/
theorem classMap_one_naturality (p : CoefficientHomologyOne.TensorCycles R L M) :
    HomologicalComplex.homologyMap (complexMap R f g h) 1 (CoefficientHomologyOne.classMap R L M p) =
      CoefficientHomologyOne.classMap R L' N (CoefficientHomologyOne.inputCycleMap R f g h p) := by
  have hp := oneCycles_naturality R f g h ((CoefficientHomologyOne.cyclesEquiv R L M).symm p)
  rw [LinearEquiv.apply_symm_apply] at hp
  rw [hp]
  change HomologicalComplex.homologyMap (complexMap R f g h) 1
    (CM.homologyπ 1 ((CoefficientHomologyOne.cyclesEquiv R L M).symm p)) =
      CN.homologyπ 1 ((CoefficientHomologyOne.cyclesEquiv R L' N).symm
        (CoefficientHomologyOne.cyclesEquiv R L' N
          (HomologicalComplex.cyclesMap (complexMap R f g h) 1
            ((CoefficientHomologyOne.cyclesEquiv R L M).symm p))))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun φ => φ ((CoefficientHomologyOne.cyclesEquiv R L M).symm p))
    (HomologicalComplex.homologyπ_naturality (complexMap R f g h) 1)

/-- The tensor-presentation input map agrees with the induced H₁ map. -/
theorem inputMap_one_eq_native :
    CoefficientHomologyOne.inputHomologyMap R f g h =
      (HomologicalComplex.homologyMap (complexMap R f g h) 1).hom := by
  apply CoefficientHomologyOne.homology_ext
  intro p
  rw [CoefficientHomologyOne.inputHomologyMap_classMap, classMap_one_naturality]

/-- For an action-annihilated tensor x ⊗ m, the H₁ map sends its class to the class of f x ⊗ g m.
-/
@[simp] theorem classOf_one_naturality (x : L) (m : M) (hx : ⁅x, m⁆ = 0) :
    HomologicalComplex.homologyMap (complexMap R f g h) 1
      (CoefficientHomologyOne.classOf R L M x m hx) =
        CoefficientHomologyOne.classOf R L' N (f x) (g m)
          (by rw [← h, hx, map_zero]) := by
  change HomologicalComplex.homologyMap (complexMap R f g h) 1
    (CoefficientHomologyOne.classMap R L M (CoefficientHomologyOne.pureCycle R L M x m hx)) = _
  rw [classMap_one_naturality]
  congr 1
  apply Subtype.ext
  rfl

end ChevalleyEilenberg.CoefficientLieMap
