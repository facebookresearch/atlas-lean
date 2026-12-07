/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Actual u-periodicity of weighted Laurent complexes

Multiplication by u moves exponent j-1 to exponent j. In the original
weighted convention it raises cochain degree by two and lowers the
weight parameter by one. Its inverse shifts the finite lower-support
bound by at most one. Both operations preserve the actual Laurent
carrier and the original mixed differential.

The degree-two shift is even, so its native cochain differential sign
is +1. The resulting native shift isomorphism is constructed from the
literal coefficient shifts; no periodicity or homology isomorphism is
supplied as an outcome hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The original u action shifts the coefficient index, degree and weighted parameter together. -/
def uCoeff : LaurentProduct.laurent (factors G p n) ⟶
    LaurentProduct.laurent (factors G (p - 1) (n + 2)) := ModuleCat.ofHom
  { toFun x := ⟨fun j => (eqToHom (by congr 2; omega) :
      factors G p n (j - 1) ⟶ factors G (p - 1) (n + 2) j) (x.val (j - 1)), by
        obtain ⟨k, hk⟩ := x.property
        refine ⟨k, ?_⟩
        intro j hj
        have hx := hk (j - 1) (by omega)
        simp only [hx, map_zero]⟩
    map_add' := by intro x y; apply Subtype.ext; funext j; exact map_add _ _ _
    map_smul' := by intro r x; apply Subtype.ext; funext j; exact map_smul _ _ _ }

/-- The actual inverse u action adds at most one permitted negative Laurent coefficient. -/
def uInvCoeff : LaurentProduct.laurent (factors G (p - 1) (n + 2)) ⟶
    LaurentProduct.laurent (factors G p n) := ModuleCat.ofHom
  { toFun x := ⟨fun j => (eqToHom (by congr 2; omega) :
      factors G (p - 1) (n + 2) (j + 1) ⟶ factors G p n j) (x.val (j + 1)), by
        obtain ⟨k, hk⟩ := x.property
        refine ⟨k + 1, ?_⟩
        intro j hj
        have hx := hk (j + 1) (by omega)
        simp only [hx, map_zero]⟩
    map_add' := by intro x y; apply Subtype.ext; funext j; exact map_add _ _ _
    map_smul' := by intro r x; apply Subtype.ext; funext j; exact map_smul _ _ _ }

/-- The inverse Laurent shift recovers every original coefficient after multiplication by u. -/
@[reassoc (attr := simp)]
theorem uCoeff_uInvCoeff : uCoeff G p n ≫ uInvCoeff G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have hw : (p - 1) + (j + 1) = p + j := by omega
  have hd : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
  have hj : j + 1 - 1 = j := by omega
  simp [uCoeff, uInvCoeff, factors, hw, hd, hj]

/-- Multiplication by u recovers every original coefficient after its actual Laurent inverse. -/
@[reassoc (attr := simp)]
theorem uInvCoeff_uCoeff : uInvCoeff G p n ≫ uCoeff G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have hw : p + (j - 1) = (p - 1) + j := by omega
  have hd : n - 2 * (j - 1) = n + 2 - 2 * j := by omega
  have hj : j - 1 + 1 = j := by omega
  simp [uCoeff, uInvCoeff, factors, hw, hd, hj]

/-- The actual u maps give the degreewise Laurent isomorphism in the original weighted convention. -/
def termIso : LaurentProduct.laurent (factors G p n) ≅
    LaurentProduct.laurent (factors G (p - 1) (n + 2)) where
  hom := uCoeff G p n
  inv := uInvCoeff G p n
  hom_inv_id := uCoeff_uInvCoeff G p n
  inv_hom_id := uInvCoeff_uCoeff G p n

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The actual u action is the native degree-two periodicity isomorphism of Laurent cochain complexes. -/
def iso (p : ℤ) : LaurentDifferential.complex M p ≅
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
      (LaurentDifferential.complex M (p - 1)) :=
  HomologicalComplex.isoOfComponents (fun n => termIso G p n) (by
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply ModuleCat.hom_ext
    intro x
    apply Subtype.ext
    funext j
    have hs : (n + 2) + 1 = (n + 1) + 2 := by omega
    have hw : (p - 1) + j = p + (j - 1) := by omega
    have hw' : (p - 1) + (j - 1) = p + (j - 1 - 1) := by omega
    have ha : n + 2 - 2 * j = n - 2 * (j - 1) := by omega
    have hb : n + 1 + 2 - 2 * j = n + 1 - 2 * (j - 1) := by omega
    have hb' : n + 2 + 1 - 2 * j = n + 1 - 2 * (j - 1) := by omega
    have ha' : n + 2 - 2 * (j - 1) = n - 2 * (j - 1 - 1) := by omega
    simp [termIso, uCoeff, CochainComplex.shiftFunctor_obj_d',
      LaurentDifferential.complex, CochainComplex.of.d,
      LaurentDifferential.differential, ambient, mixedEntry, factors,
      hs, hw, hw', ha, hb, hb', ha'])

/-- The periodicity map has precisely the original degreewise coefficient shift. -/
@[simp]
theorem iso_hom_f (p n : ℤ) : (iso M p).hom.f n = uCoeff G p n := rfl

/-- The inverse periodicity map has the actual finite-tail Laurent inverse coefficients. -/
@[simp]
theorem iso_inv_f (p n : ℤ) : (iso M p).inv.f n = uInvCoeff G p n := rfl

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
