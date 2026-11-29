/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerTerms
public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public meta import Lean.Elab.Tactic.NormCast

/-!
# Finite Tor Euler additivity from actual horseshoe resolutions

For a short-exact module sequence, bounded projective resolutions of its endpoints give
the actual horseshoe resolution of its middle. Its computed degree terms are the biproducts
of the two endpoint terms. Additive tensoring retains these coordinates, so finite tensor
lengths pass to the middle without any coefficient-flatness assumption.

The finite Tor Euler characteristic constructed from the middle horseshoe is the sum of
the two endpoint invariants. The coefficient and scalar carriers retain the common universe
of the original finite-Tor interface. No middle support, middle finite length or desired
Tor isomorphism is supplied as a separate premise.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
  {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
  (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃)

private abbrev middle : ProjectiveResolution S.X₂ :=
  (ProjectiveResolution.horseshoe hS P₁ P₃).middle

private def middleProductIso (j : ℕ) :
    (middle (R := R) hS P₁ P₃).complex.X j ≅
      ModuleCat.of R (P₁.complex.X j × P₃.complex.X j) :=
  ProjectiveResolution.horseshoe_middle_X_iso hS P₁ P₃ j ≪≫
    ModuleCat.biprodIsoProd (P₁.complex.X j) (P₃.complex.X j)

private def tensorMiddleProductIso (j : ℕ) :
    ((tensoringLeft (ModuleCat.{u} R)).obj M).obj ((middle (R := R) hS P₁ P₃).complex.X j) ≅
      ModuleCat.of R
        ((((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)) ×
          (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j))) :=
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M
  letI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  F.mapIso (ProjectiveResolution.horseshoe_middle_X_iso hS P₁ P₃ j) ≪≫
    F.mapBiprod (P₁.complex.X j) (P₃.complex.X j) ≪≫
      ModuleCat.biprodIsoProd (F.obj (P₁.complex.X j)) (F.obj (P₃.complex.X j))

private theorem middle_support (c : ℕ)
    (hbound₁ : ∀ j : ℕ, c ≤ j → IsZero (P₁.complex.X j))
    (hbound₃ : ∀ j : ℕ, c ≤ j → IsZero (P₃.complex.X j))
    (j : ℕ) (hj : c ≤ j) : IsZero ((middle (R := R) hS P₁ P₃).complex.X j) := by
  have : Subsingleton (P₁.complex.X j) := ModuleCat.isZero_iff_subsingleton.mp (hbound₁ j hj)
  have : Subsingleton (P₃.complex.X j) := ModuleCat.isZero_iff_subsingleton.mp (hbound₃ j hj)
  have hz : IsZero (ModuleCat.of R (P₁.complex.X j × P₃.complex.X j)) :=
    ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  exact hz.of_iso (middleProductIso R hS P₁ P₃ j)

private theorem tensorMiddle_length (j : ℕ) :
    Module.length R
        (((tensoringLeft (ModuleCat.{u} R)).obj M).obj ((middle (R := R) hS P₁ P₃).complex.X j)) =
      Module.length R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)) +
        Module.length R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j)) :=
  (tensorMiddleProductIso R M hS P₁ P₃ j).toLinearEquiv.length_eq.trans
    (Module.length_prod R
      (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j))
      (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j)))

private theorem tensorMiddle_finiteLength (c : ℕ)
    (hterms₁ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)))
    (hterms₃ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j)))
    (j : ℕ) (hj : j < c) :
    IsFiniteLength R
      (((tensoringLeft (ModuleCat.{u} R)).obj M).obj ((middle (R := R) hS P₁ P₃).complex.X j)) := by
  apply Module.length_ne_top_iff.mp
  rw [tensorMiddle_length R M hS P₁ P₃ j]
  intro ht
  rcases (ENat.add_eq_top
    (a := Module.length R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)))
    (b := Module.length R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j)))).mp ht
    with ht | ht
  · exact (Module.length_ne_top_iff.mpr (hterms₁ j hj)) ht
  · exact (Module.length_ne_top_iff.mpr (hterms₃ j hj)) ht

/-- Construct finite Tor data for the middle of a short-exact module sequence from its actual
horseshoe resolution. Only the two endpoint support bounds and finite tensor-term lengths
are input assumptions; the middle properties are earned from computed biproduct coordinates.
The coefficient need not be flat and the common cutoff may be zero. -/
def ofHorseshoe (c : ℕ)
    (hbound₁ : ∀ j : ℕ, c ≤ j → IsZero (P₁.complex.X j))
    (hbound₃ : ∀ j : ℕ, c ≤ j → IsZero (P₃.complex.X j))
    (hterms₁ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)))
    (hterms₃ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j))) :
    FiniteTorData R M S.X₂ :=
  ofResolution R M (middle (R := R) hS P₁ P₃) c
    (middle_support R hS P₁ P₃ c hbound₁ hbound₃)
    (tensorMiddle_finiteLength R M hS P₁ P₃ c hterms₁ hterms₃)

/-- For a commutative ring and modules in its carrier universe, the finite Tor Euler
characteristic of the middle horseshoe is the sum of the two endpoint invariants. The
middle data are constructed by ofHorseshoe; coefficient flatness and Tor outcome certificates
are not assumptions. -/
theorem euler_horseshoe_additive (c : ℕ)
    (hbound₁ : ∀ j : ℕ, c ≤ j → IsZero (P₁.complex.X j))
    (hbound₃ : ∀ j : ℕ, c ≤ j → IsZero (P₃.complex.X j))
    (hterms₁ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₁.complex.X j)))
    (hterms₃ : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P₃.complex.X j))) :
    torEulerCharacteristic R
        (ofHorseshoe R M hS P₁ P₃ c hbound₁ hbound₃ hterms₁ hterms₃) =
      torEulerCharacteristic R (ofResolution R M P₁ c hbound₁ hterms₁) +
        torEulerCharacteristic R (ofResolution R M P₃ c hbound₃ hterms₃) := by
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M
  have hm := euler_eq_tensorTerms R M (middle (R := R) hS P₁ P₃) c
    (middle_support R hS P₁ P₃ c hbound₁ hbound₃)
    (tensorMiddle_finiteLength R M hS P₁ P₃ c hterms₁ hterms₃)
  have h₁ := euler_eq_tensorTerms R M P₁ c hbound₁ hterms₁
  have h₃ := euler_eq_tensorTerms R M P₃ c hbound₃ hterms₃
  calc
    _ = ∑ j ∈ Finset.range c, (-1 : ℤ) ^ j *
        (Module.length R (F.obj ((middle (R := R) hS P₁ P₃).complex.X j))).toNat := hm
    _ = (∑ j ∈ Finset.range c, (-1 : ℤ) ^ j *
        (Module.length R (F.obj (P₁.complex.X j))).toNat) +
        (∑ j ∈ Finset.range c, (-1 : ℤ) ^ j * (Module.length R (F.obj (P₃.complex.X j))).toNat) :=
          by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hl := (congrArg ENat.toNat (tensorMiddle_length R M hS P₁ P₃ j)).trans
        (ENat.toNat_add (Module.length_ne_top_iff.mpr (hterms₁ j (Finset.mem_range.mp hj)))
          (Module.length_ne_top_iff.mpr (hterms₃ j (Finset.mem_range.mp hj))))
      have hi : ((Module.length R (F.obj ((middle (R := R) hS P₁ P₃).complex.X j))).toNat : ℤ) =
          (Module.length R (F.obj (P₁.complex.X j))).toNat +
            (Module.length R (F.obj (P₃.complex.X j))).toNat := by exact_mod_cast hl
      rw [hi, mul_add]
    _ = _ := congrArg₂ (fun a b : ℤ => a + b) h₁.symm h₃.symm

end CategoryTheory.FiniteTorData
