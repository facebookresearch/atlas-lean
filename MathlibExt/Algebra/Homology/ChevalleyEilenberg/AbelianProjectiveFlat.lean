/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyProjectiveFlatFunctor
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.Abelian

/-!
# Earned projective-flat CE certificates for free abelian Lie algebras

For an abelian Lie algebra the existing CE boundary vanishes by its
native recursion. Free coefficients give free exterior-power terms.
The actual native zero-differential homology comparison then proves
flat homology. Thus a free abelian Lie algebra supplies the coefficient
hypotheses for the earned CE homology coalgebra functor, without a
tensorator or homology-flatness certificate as input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.UniverseTensor

universe u v

namespace ChevalleyEilenberg.AbelianProjectiveFlat

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L] [IsLieAbelian L]
local notation "C" => (canonicalChainData R L).complex

/-- The adjoint exterior action is zero when the actual Lie bracket is zero. -/
theorem adjointAction_zero (x : L) : adjointAction R L x = 0 := by
  have h : LieAlgebra.ad R L x = 0 := by
    ext y
    exact LieModule.IsTrivial.trivial x y
  rw [adjointAction, LieHom.comp_apply, h, map_zero]

/-- The existing native CE boundary vanishes on an abelian Lie algebra. -/
theorem boundary_zero (a : ExteriorAlgebra R L) : boundary R L a = 0 := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => exact boundary_algebraMap R L r
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | ι_mul x a ha =>
    rw [boundary_ι_mul, adjointAction_zero, LinearMap.zero_apply, ha, mul_zero,
      neg_zero, sub_zero]

/-- Every actual homogeneous CE differential is zero for an abelian Lie algebra. -/
theorem differential_zero (n : ℕ) : differential R L n = 0 := by
  ext a
  apply Subtype.ext
  rw [differential_coe, boundary_zero]
  rfl

/-- The canonical CE complex has structural zero differentials in every degree. -/
theorem complex_zeroDifferential : HomologicalComplex.ZeroDifferential C := by
  intro i j
  by_cases h : i = j + 1
  · subst i
    rw [ChainData.complex_d_succ]
    change ModuleCat.ofHom (differential R L j) = 0
    rw [differential_zero]
    rfl
  · exact C.shape i j h

variable [Module.Free R L]

/-- Native freeness of exterior powers gives projective actual CE terms. -/
theorem terms_projective (n : ℕ) : Projective (C.X n) := by
  change Projective (ModuleCat.of R (⋀[R]^n L))
  infer_instance

/-- Native zero-differential homology and projective terms earn flat actual CE homology. -/
theorem homology_flat (n : ℕ) : Module.Flat R (C.homology n) := by
  letI : Module.Flat R (C.X n) :=
    HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective C
      (terms_projective R L) n
  exact Module.Flat.of_linearEquiv
    (C.zeroDifferentialHomologyIso n (complex_zeroDifferential R L)).symm.toLinearEquiv

/-- A free abelian Lie algebra supplies the actual hypotheses of the earned CE homology functor. -/
def eligible : HomologyProjectiveFlat.Eligible R where
  obj := canonicalModel R L
  property := ⟨terms_projective R L, homology_flat R L⟩

end ChevalleyEilenberg.AbelianProjectiveFlat
