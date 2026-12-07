/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorConnection

/-!
# Actual curvature on induced Hom and A-balanced tensor coefficients

The Hom connection has curvature κ_N f−f κ_M. The balanced
tensor connection has curvature κ_M⊗id+id⊗κ_N. Both formulas
follow by expanding the actual induced connection maps; their
cross terms cancel. Each selected bracket connection is retained,
and neither flatness nor a desired curvature equation is an input.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]

/-- The actual A-linear Hom endomorphism formed from the two coefficient curvature maps. -/
def homCurvatureMap (s : M →ₗ[A] M) (t : N →ₗ[A] N) : (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] N) where
  toFun f := t.comp f - f.comp s
  map_add' f g := by
    ext m
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add]
    abel
  map_smul' a f := by
    ext m
    change t (a • f m) - a • f (s m) = a • (t (f m) - f (s m))
    rw [map_smul, smul_sub]

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual Hom coefficient curvature has its minus sign on precomposition by source curvature. -/
theorem homConnection_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M →ₗ[A] N) D E
        (homConnection k A D cM cN) (homConnection k A E eM eN) (homConnection k A ⁅D, E⁆ rM rN) =
      homCurvatureMap A (CoefficientConnection.curvature k A M D E cM eM rM)
        (CoefficientConnection.curvature k A N D E cN eN rN) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro m
  change (cN.map (eN.map (f m) - f (eM.map m)) -
      (eN.map (f (cM.map m)) - f (eM.map (cM.map m)))) -
    (eN.map (cN.map (f m) - f (cM.map m)) -
      (cN.map (f (eM.map m)) - f (cM.map (eM.map m)))) -
    (rN.map (f m) - f (rM.map m)) =
    (cN.map (eN.map (f m)) - eN.map (cN.map (f m)) - rN.map (f m)) -
      f (cM.map (eM.map m) - eM.map (cM.map m) - rM.map m)
  simp only [map_sub]
  abel

/-- The actual balanced tensor curvature is the sum of the two native tensor endomorphisms. -/
theorem tensorConnection_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M ⊗[A] N) D E
        (tensorConnection k A D cM cN) (tensorConnection k A E eM eN)
        (tensorConnection k A ⁅D, E⁆ rM rN) =
      TensorProduct.map (CoefficientConnection.curvature k A M D E cM eM rM) LinearMap.id +
        TensorProduct.map LinearMap.id (CoefficientConnection.curvature k A N D E cN eN rN) := by
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  change (tensorConnection k A D cM cN).map
      ((tensorConnection k A E eM eN).map (m ⊗ₜ[A] n)) -
    (tensorConnection k A E eM eN).map
      ((tensorConnection k A D cM cN).map (m ⊗ₜ[A] n)) -
    (tensorConnection k A ⁅D, E⁆ rM rN).map (m ⊗ₜ[A] n) =
    (cM.map (eM.map m) - eM.map (cM.map m) - rM.map m) ⊗ₜ[A] n +
      m ⊗ₜ[A] (cN.map (eN.map n) - eN.map (cN.map n) - rN.map n)
  simp only [tensorConnection_tmul, map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The actual tensor curvature formula retains its two coefficient actions on every pure tensor. -/
theorem tensorConnection_curvature_tmul (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆)
    (m : M) (n : N) :
    CoefficientConnection.curvature k A (M ⊗[A] N) D E
        (tensorConnection k A D cM cN) (tensorConnection k A E eM eN)
        (tensorConnection k A ⁅D, E⁆ rM rN) (m ⊗ₜ[A] n) =
      CoefficientConnection.curvature k A M D E cM eM rM m ⊗ₜ[A] n +
        m ⊗ₜ[A] CoefficientConnection.curvature k A N D E cN eN rN n := by
  rw [tensorConnection_curvature]
  simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
