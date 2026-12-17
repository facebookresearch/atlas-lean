/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonHomotopy

/-!
# Given augmented comparisons over an object isomorphism

Let $f:X\cong Y$ be an isomorphism in an abelian category and let $P\to X$, $Q\to Y$
be projective resolutions. Given augmented maps $\phi:P\to Q$ over $f$ and
$\psi:Q\to P$ over $f^{-1}$, their original chain maps give a homotopy equivalence.
Both inverse homotopies follow from the same original augmentations.

Coefficient functors preserve this actual equivalence, and its isomorphism in the
homotopy category retains the given forward and reverse maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- For projective resolutions $P\to X$, $Q\to Y$ and an object isomorphism $f:X\cong Y$,
the given augmented maps over $f,f^{-1}$ form a homotopy equivalence with both original
chain maps retained.

Source: derived here.
-/
def givenIsoResolutionHomotopyEquiv (f : X ≅ Y)
    (φ : ProjectiveResolution.Hom P Q f.hom) (ψ : ProjectiveResolution.Hom Q P f.inv) :
    HomotopyEquiv P.complex Q.complex where
  hom := φ.hom
  inv := ψ.hom
  homotopyHomInvId := by
    let a : ProjectiveResolution.Hom P P (𝟙 X) := (φ.comp ψ).cast f.hom_inv_id
    let b := ProjectiveResolution.Hom.id P
    exact liftHomotopy (𝟙 X) a.hom b.hom a.hom_comp_π b.hom_comp_π
  homotopyInvHomId := by
    let a : ProjectiveResolution.Hom Q Q (𝟙 Y) := (ψ.comp φ).cast f.inv_hom_id
    let b := ProjectiveResolution.Hom.id Q
    exact liftHomotopy (𝟙 Y) a.hom b.hom a.hom_comp_π b.hom_comp_π

/-- For the actual augmented comparison over $f:X\cong Y$ between projective
resolutions, the constructed equivalence has forward map exactly $\phi$.

Source: derived here.
-/
@[simp] theorem givenIsoResolutionHomotopyEquiv_hom (f : X ≅ Y)
    (φ : ProjectiveResolution.Hom P Q f.hom) (ψ : ProjectiveResolution.Hom Q P f.inv) :
    (givenIsoResolutionHomotopyEquiv P Q f φ ψ).hom = φ.hom := rfl

/-- For the actual augmented comparison over $f:X\cong Y$ between projective
resolutions, the constructed equivalence has reverse map exactly $\psi$.

Source: derived here.
-/
@[simp] theorem givenIsoResolutionHomotopyEquiv_inv (f : X ≅ Y)
    (φ : ProjectiveResolution.Hom P Q f.hom) (ψ : ProjectiveResolution.Hom Q P f.inv) :
    (givenIsoResolutionHomotopyEquiv P Q f φ ψ).inv = ψ.hom := rfl

/-- For projective resolutions and given augmented maps over an object isomorphism,
passage to homotopy classes gives an isomorphism with those same original map classes.

Source: derived here.
-/
def givenIsoResolutionIso (f : X ≅ Y)
    (φ : ProjectiveResolution.Hom P Q f.hom) (ψ : ProjectiveResolution.Hom Q P f.inv) :
    (HomotopyCategory.quotient C _).obj P.complex ≅
      (HomotopyCategory.quotient C _).obj Q.complex :=
  HomotopyCategory.isoOfHomotopyEquiv (givenIsoResolutionHomotopyEquiv P Q f φ ψ)

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

/-- An additive coefficient functor to a preadditive category maps the actual
homotopy equivalence of given augmented comparisons over $f:X\cong Y$ to an
equivalence of the original mapped complexes.

Source: derived here.
-/
def mappedGivenIsoResolutionHomotopyEquiv (f : X ≅ Y)
    (φ : ProjectiveResolution.Hom P Q f.hom) (ψ : ProjectiveResolution.Hom Q P f.inv) :
    HomotopyEquiv ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)
      ((F.mapHomologicalComplex (.down ℕ)).obj Q.complex) :=
  F.mapHomotopyEquiv (givenIsoResolutionHomotopyEquiv P Q f φ ψ)

end CategoryTheory.ProjectiveResolution
