/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.FractionRationalizationExact
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteScalarIsomorphismVanishing
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Acyclicity of rationalized coefficients

For a characteristic-zero fraction field `K`, positive integer scalars act
invertibly on `K ⊗[R] M`. Integer torsion of continuous cohomology then proves
positive-degree vanishing with coefficients in this rationalization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uK v w

namespace TopRep.FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{max uK w} R G) [DiscreteTopology M]

/-- The group action on rationalization commutes with fraction-field scalars. -/
theorem rationalObject_map_smul (g : G) (a : K) (x : rationalObject (K := K) M) :
    (rationalObject (K := K) M).ρ g (a • x) = a • (rationalObject (K := K) M).ρ g x := by
  change (TensorProduct.AlgebraTensorModule.lTensor K K (M.ρ g).toLinearMap) (a • x) =
    a • (TensorProduct.AlgebraTensorModule.lTensor K K (M.ρ g).toLinearMap) x
  exact (TensorProduct.AlgebraTensorModule.lTensor K K (M.ρ g).toLinearMap).map_smul a x

/-- A positive integer scalar acts invertibly on rationalized coefficients. -/
theorem rationalObject_nsmul_id_isIso (n : ℕ) (hn : 0 < n) :
    IsIso (n • (𝟙 (rationalObject (K := K) M))) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  let v : rationalObject (K := K) M ⟶ rationalObject (K := K) M :=
    ConcreteCategory.ofHom (C := TopRep R G)
      { toLinearMap := (Algebra.lsmul R (A := K) R (K ⊗[R] M)) (n : K)⁻¹
        cont := continuous_of_discreteTopology
        isIntertwining' g := by
          ext x
          exact (rationalObject_map_smul (K := K) M g (n : K)⁻¹ x).symm }
  let e : rationalObject (K := K) M ≅ rationalObject (K := K) M :=
    { hom := n • 𝟙 _
      inv := v
      hom_inv_id := by
        apply TopRep.hom_ext
        ext x
        change (n : K)⁻¹ • (n • x) = x
        rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hnK, one_smul]
      inv_hom_id := by
        apply TopRep.hom_ext
        ext x
        change n • ((n : K)⁻¹ • x) = x
        rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hnK, one_smul] }
  have h : IsIso e.hom := inferInstance
  exact h

variable [CompactSpace G] [ZeroDimensionalSpace G]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})

/-- Rationalized coefficients have zero positive-degree continuous cohomology. -/
theorem rationalObject_continuousCohomology_isZero (n : ℕ) :
    IsZero (continuousCohomology (n + 1) (rationalObject (K := K) M)).toModuleCat :=
  ContinuousCohomology.isZero_succ_of_discrete_scalarIsomorphisms
    (rationalObject (K := K) M) (rationalObject_openStabilizers (K := K) M hM)
    (rationalObject_nsmul_id_isIso (K := K) M) n

end TopRep.FractionRationalization
