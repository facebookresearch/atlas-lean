/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBI
public import MathlibExt.Algebra.Homology.Hochschild.ResolvedNormalizedShuffle
public import MathlibExt.LinearAlgebra.TensorPower.ShuffleOneOne

/-!
# Odd-column projection, Connes boundary and signed normalized shuffle

The original norm in odd column one projects to the original Connes boundary.
In degree one, normalization removes its two unit-tail terms and leaves the
actual signed (1,1) shuffle on unit-head regular words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct MonoidalCategory

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k]
local notation "C" => ModuleCat.{max u v} k

local instance : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{u, v} (R := k)
local instance : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{u, v} (R := k)
local instance : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{u, v} (R := k)
local instance : MonoidalLinear k C :=
  ModuleCat.UniverseTensor.monoidalLinear.{u, v} (R := k)
local instance (K L : ChainComplex C ℕ) : HomologicalComplex.HasTensor K L :=
  HomologicalComplex₂.hasTotalDownNat _

variable (A : Type (max u v)) [CommRing A] [Algebra k A]

/-- The original odd-column norm projects to the original degree-one Connes operator. -/
@[reassoc]
theorem oddColumn_norm_B_one :
    N k A 1 ≫ cyclicι k A 1 1 2 rfl ≫ (projection k A).f 2 =
      (regularMixed k A).B 1 ≫ connesι k A 0 2 2 rfl := by
  rw [cyclicι_projection, projectionCell_odd, B_eq]
  rfl

/-- The actual regular Connes boundary followed by the original normalization. -/
def normalizedConnesWord (a b : A) : (Symmetric.normalizedChainComplex k A A).X 2 :=
  ((Symmetric.normalizationProjection k A A).f 2).hom
    (((regularMixed k A).B 1).hom
      (a ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => b)))

/-- The original signed pairing, with unit coefficients, normalized in its target. -/
def signedNormalizedPair (a b : A) : (Symmetric.normalizedChainComplex k A A).X 2 :=
  ((Symmetric.normalizationProjection k A A).f 2).hom
    (((Symmetric.pairing k A A).pair 1 1).hom
      ((ULift.up (1 : A) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => a)) ⊗ₜ[k]
        ((1 : A) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => b))))

private theorem normalized_unit_tail (a b : A) :
    ((Symmetric.normalizationProjection k A A).f 2).hom
      (a ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons 1 (fun _ : Fin 1 => b))) = 0 := by
  rw [Symmetric.normalizationProjection, normalizationProjection_f,
    normalizationLevelMap_tmul_tprod]
  have h1 : (unitSubmodule k A).mkQ (1 : A) = 0 :=
    (Submodule.Quotient.eq_zero_iff_mem).mpr (one_mem_unitSubmodule k A)
  have hz : PiTensorProduct.tprod k
      (fun i : Fin 2 => (unitSubmodule k A).mkQ
        (Fin.cons (1 : A) (fun _ : Fin 1 => b) i)) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero 0 h1
  rw [hz, TensorProduct.tmul_zero]

/-- The actual degree-one normalized Connes boundary is the original signed
shuffle on unit-head words, with no characteristic or flatness premise. -/
theorem normalizedConnesWord_eq_signedNormalizedPair (a b : A) :
    normalizedConnesWord k A a b = signedNormalizedPair k A a b := by
  have hB : (regularMixed k A).B 1 = NonUnital.connesBoundary k A 1 :=
    NonUnital.connesBoundaryHomotopy_hom k A 1
  rw [normalizedConnesWord, signedNormalizedPair, hB,
    NonUnital.connesBoundary_one_tprod, Symmetric.pairing_pair_as_tmul,
    TensorPower.signedShuffleProduct_one_one_tprod, one_smul,
    TensorProduct.tmul_sub, map_sub]
  simp only [map_add, map_sub, normalized_unit_tail, add_zero, sub_zero]

end ModuleCat.Algebra.Hochschild.CyclicConnes
