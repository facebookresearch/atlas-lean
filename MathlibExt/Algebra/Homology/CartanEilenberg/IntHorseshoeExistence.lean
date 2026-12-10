/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeExtension

/-!
# Full-integer Cartan--Eilenberg resolutions from two ordinary horseshoes

Every field of the existing native integer record is constructed from the
two genuine horseshoes. In an abelian category with enough injectives,
ordinary injective resolutions in the opposite construction suffice. The
factory is an objectwise choice; no strict additive replacement functor or
strict functoriality of those choices is asserted.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

/-- Assemble the actual native integer record. The column-zero fact is
earned by the normalized endpoint construction below. -/
def cartanEilenberg
    (hzero : ∀ p : ℤ, IsZero (A.X p) → ∀ n : ℕ,
      IsZero ((P.termResolution p).complex.X n)) : CartanEilenbergResolutionInt A where
  bicomplex := P.integerBicomplex
  vanishes := P.integerBicomplex_vanishes
  col_zero := P.integerBicomplex_col_zero hzero
  projective := P.integerBicomplex_projective
  aug := P.integerAugmentation
  aug_vertical_zero := P.integerAugmentation_vertical_zero
  boundariesAug p := (P.integerBoundaryResolution p).π
  homologyAug p := (P.integerHomologyResolution p).π
  boundaries_aug_zero := P.integerBoundaryResolution_π_zero
  homology_aug_zero := P.integerHomologyResolution_π_zero
  boundaries_resolution p := ⟨P.integerBoundaryResolution p, rfl, rfl⟩
  homology_resolution p := ⟨P.integerHomologyResolution p, rfl, rfl⟩

end CategoryTheory.CartanEilenbergHorseshoesInt

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A full-integer projective CE resolution from ordinary projective
resolutions and the two genuine horseshoes. -/
def ofProjectiveResolutions [HasProjectiveResolutions C] (A : ChainComplex C ℤ) :
    CartanEilenbergResolutionInt A :=
  (CartanEilenbergHorseshoesInt.of A).cartanEilenberg
    (CartanEilenbergHorseshoesInt.of_term_X_isZero A)

/-- A genuine full-integer injective CE model exists under ordinary enough
injectives, through native object resolutions and projective op-duality. -/
def ofEnoughInjectives [EnoughInjectives C] (A : CochainComplex C ℤ) :
    CartanEilenbergResolutionInt A.op :=
  (CartanEilenbergHorseshoesInt.ofEnoughInjectives A).cartanEilenberg
    (fun p hp n => CartanEilenbergHorseshoesInt.ofEnoughInjectives_term_X_isZero
      A p hp.unop n)

@[simp]
theorem ofEnoughInjectives_bicomplex [EnoughInjectives C] (A : CochainComplex C ℤ) :
    (ofEnoughInjectives A).bicomplex =
      (CartanEilenbergHorseshoesInt.ofEnoughInjectives A).integerBicomplex := rfl

@[simp]
theorem ofEnoughInjectives_aug [EnoughInjectives C] (A : CochainComplex C ℤ) :
    (ofEnoughInjectives A).aug =
      (CartanEilenbergHorseshoesInt.ofEnoughInjectives A).integerAugmentation := rfl

theorem nonempty_ofEnoughInjectives [EnoughInjectives C] (A : CochainComplex C ℤ) :
    Nonempty (CartanEilenbergResolutionInt A.op) := ⟨ofEnoughInjectives A⟩

end CategoryTheory.CartanEilenbergResolutionInt
