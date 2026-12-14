/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSource
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The scalar coordinate of a regular single-source cochain

For any ring R, a homogeneous cochain from R placed in degree zero is
identified with its original target-term value at one. The equivalence is
integer-linear; for commutative R the same coordinate is R-linear.

The construction composes the native single-source Hom coordinate with
`ModuleCat.homLinearEquiv` and `LinearMap.ringLmapEquivSelf`. Differential
and target-morphism naturality follow from the original component maps.
No target support, closed-cochain or Maurer–Cartan hypothesis is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u

section Ring

variable (R : Type u) [Ring R]

/-- For any ring, evaluation at the original regular-source element one
is an integer-linear equivalence with the target term. -/
def singleSourceTermIntLinearEquiv
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n ≃ₗ[ℤ] A.X n :=
  (singleSourceHomLinearEquiv ℤ (ModuleCat.of R R) A n).trans
    ((ModuleCat.homLinearEquiv :
      (ModuleCat.of R R ⟶ A.X n) ≃ₗ[ℤ] (R →ₗ[R] A.X n)).trans
        (LinearMap.ringLmapEquivSelf R ℤ (A.X n)))

/-- The coordinate is the original homogeneous component evaluated at
one through the native regular-source chart. -/
theorem singleSourceTermIntLinearEquiv_apply
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermIntLinearEquiv R A n z =
      (z.v 0 n (zero_add n)).hom
        ((singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).inv.hom (1 : R)) := rfl

/-- The scalar coordinate carries the actual Hom differential to the
target complex differential, including nonclosed cochains. -/
theorem singleSourceTermIntLinearEquiv_δ
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermIntLinearEquiv R A (n + 1) (HomComplex.δ n (n + 1) z) =
      (A.d n (n + 1)).hom (singleSourceTermIntLinearEquiv R A n z) := by
  have h := congrArg (fun f : ModuleCat.of R R ⟶ A.X (n + 1) => f.hom (1 : R))
    (singleSourceHomAddEquiv_δ (ModuleCat.of R R) A n z)
  change singleSourceTermIntLinearEquiv R A (n + 1) (HomComplex.δ n (n + 1) z) =
    (A.d n (n + 1)).hom (singleSourceTermIntLinearEquiv R A n z) at h
  exact h

/-- The scalar coordinate is natural through the original component of
any target complex morphism. -/
theorem singleSourceTermIntLinearEquiv_comp_ofHom
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (φ : A ⟶ B) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermIntLinearEquiv R B n (z.comp (ofHom φ) (add_zero n)) =
      (φ.f n).hom (singleSourceTermIntLinearEquiv R A n z) := by
  have h := congrArg (fun f : ModuleCat.of R R ⟶ B.X n => f.hom (1 : R))
    (singleSourceHomAddEquiv_comp_ofHom (ModuleCat.of R R) φ n z)
  change singleSourceTermIntLinearEquiv R B n (z.comp (ofHom φ) (add_zero n)) =
    (φ.f n).hom (singleSourceTermIntLinearEquiv R A n z) at h
  exact h

/-- The inverse coordinate preserves the actual target differential. -/
theorem singleSourceTermIntLinearEquiv_symm_δ
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (x : A.X n) :
    HomComplex.δ n (n + 1) ((singleSourceTermIntLinearEquiv R A n).symm x) =
      (singleSourceTermIntLinearEquiv R A (n + 1)).symm ((A.d n (n + 1)).hom x) := by
  apply (singleSourceTermIntLinearEquiv R A (n + 1)).injective
  rw [singleSourceTermIntLinearEquiv_δ]
  simp only [LinearEquiv.apply_symm_apply]

/-- The inverse coordinate preserves arbitrary target maps. -/
theorem singleSourceTermIntLinearEquiv_symm_comp_ofHom
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (φ : A ⟶ B) (n : ℤ) (x : A.X n) :
    ((singleSourceTermIntLinearEquiv R A n).symm x).comp (ofHom φ) (add_zero n) =
      (singleSourceTermIntLinearEquiv R B n).symm ((φ.f n).hom x) := by
  apply (singleSourceTermIntLinearEquiv R B n).injective
  rw [singleSourceTermIntLinearEquiv_comp_ofHom]
  simp only [LinearEquiv.apply_symm_apply]

end Ring

section CommRing

variable (R : Type u) [CommRing R]

/-- For commutative R, the same original scalar coordinate is R-linear. -/
def singleSourceTermLinearEquiv
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n ≃ₗ[R] A.X n :=
  (singleSourceHomLinearEquiv R (ModuleCat.of R R) A n).trans
    ((ModuleCat.homLinearEquiv :
      (ModuleCat.of R R ⟶ A.X n) ≃ₗ[R] (R →ₗ[R] A.X n)).trans
        (LinearMap.ringLmapEquivSelf R R (A.X n)))

/-- Both scalar structures retain the same actual coordinate function. -/
theorem singleSourceTermLinearEquiv_apply
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermLinearEquiv R A n z = singleSourceTermIntLinearEquiv R A n z := rfl

/-- R-linear scalar coordinates intertwine the original Hom differential. -/
theorem singleSourceTermLinearEquiv_δ
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermLinearEquiv R A (n + 1) (HomComplex.δ n (n + 1) z) =
      (A.d n (n + 1)).hom (singleSourceTermLinearEquiv R A n z) :=
  singleSourceTermIntLinearEquiv_δ R A n z

/-- R-linear scalar coordinates are natural through the actual target map. -/
theorem singleSourceTermLinearEquiv_comp_ofHom
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (φ : A ⟶ B) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
      (ModuleCat.of R R)) A n) :
    singleSourceTermLinearEquiv R B n (z.comp (ofHom φ) (add_zero n)) =
      (φ.f n).hom (singleSourceTermLinearEquiv R A n z) :=
  singleSourceTermIntLinearEquiv_comp_ofHom R φ n z

end CommRing

end CochainComplex.HomComplex.Cochain
