/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.FiniteFactorInverse

/-!
# Hom–tensor isomorphisms for a bounded finite-projective factor

For integer cochain complexes P,J,U over a commutative ring R, the
signed map Hom(P,J)⊗U→Hom(P,J⊗U) is an isomorphism when U is bounded
and each U-term is finite over R and projective in R-Mod_v. Its inverse is the
finite signed component sum, and the differential equation assembles
these maps into an isomorphism of complexes. P,J remain arbitrary,
with the ring and carrier universes independent.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace CochainComplex.ModuleTensor

universe u v

variable (R : Type u) [CommRing R]
  (P J U : CochainComplex (ModuleCat.{v} R) ℤ)
  [∀ b : ℤ, CategoryTheory.Projective (U.X b)] [∀ b : ℤ, Module.Finite R (U.X b)]

/-- The signed degree map is invertible when U is bounded and termwise finite-projective. -/
def finiteFactorHomTensorXIso (L N : ℤ)
    (hUlo : ∀ b : ℤ, b < L → IsZero (U.X b))
    (hUhi : ∀ b : ℤ, N < b → IsZero (U.X b)) (n : ℤ) :
    (complexAt R (linearComplex R P J) U).X n ≅
      (linearComplex R P (complexAt R J U)).X n :=
  (LinearEquiv.ofLinearMap (homTensorDegree R P J U n).hom
    (homTensorFiniteFactorInverseDegree R P J U L N n)
    (by
      apply LinearMap.ext
      intro z
      exact homTensorFiniteFactorInverseDegree_rightInverse R P J U L N n hUlo hUhi z)
    (by
      apply LinearMap.ext
      intro z
      exact homTensorFiniteFactorInverseDegree_leftInverse R P J U L N n hUlo hUhi z)).toModuleIso

/-- The actual cochain object Iso uses the same signed degree maps
and the differential square. -/
def finiteFactorHomTensorIso (L N : ℤ)
    (hUlo : ∀ b : ℤ, b < L → IsZero (U.X b))
    (hUhi : ∀ b : ℤ, N < b → IsZero (U.X b)) :
    complexAt R (linearComplex R P J) U ≅ linearComplex R P (complexAt R J U) :=
  HomologicalComplex.Hom.isoOfComponents
    (finiteFactorHomTensorXIso R P J U L N hUlo hUhi) (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      exact homTensorDegree_comm R P J U n)

/-- Its hom is the actual unrestricted cochain comparison, including
the source-index signs and all noninvertible variable maps. -/
theorem finiteFactorHomTensorIso_hom (L N : ℤ)
    (hUlo : ∀ b : ℤ, b < L → IsZero (U.X b))
    (hUhi : ∀ b : ℤ, N < b → IsZero (U.X b)) :
    (finiteFactorHomTensorIso R P J U L N hUlo hUhi).hom = homTensorComparison R P J U := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The inverse component is exactly the signed finite sum of the original
projected integer-product/coefficient inverses and native coprojections. -/
theorem finiteFactorHomTensorIso_inv_f (L N : ℤ)
    (hUlo : ∀ b : ℤ, b < L → IsZero (U.X b))
    (hUhi : ∀ b : ℤ, N < b → IsZero (U.X b)) (n : ℤ) :
    ((finiteFactorHomTensorIso R P J U L N hUlo hUhi).inv.f n).hom =
      homTensorFiniteFactorInverseDegree R P J U L N n := rfl

end CochainComplex.ModuleTensor
