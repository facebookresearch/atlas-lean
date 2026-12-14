/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# The five-term sequence of a first-quadrant cohomological spectral object

The maps in this file belong to the same native `E₂` spectral sequence. In
particular, the transgression is its differential from `(0, 1)` to `(2, 0)`.
Exactness follows from the spectral object's long exact sequence for the
intervals `[0, 1)` and `[1, ⊤)`. First-quadrant vanishing identifies the latter
interval in total degree one with `[1, 2)`; this is an earned isomorphism.

No convergence, edge, differential, or exactness map is supplied as input.
-/

@[expose] public section

namespace CategoryTheory.Abelian.SpectralObject

open Category Limits ComposableArrows
open SpectralSequenceDataCore

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (X : SpectralObject C EInt) [X.IsFirstQuadrant]

private abbrev f₀₁ : (0 : EInt) ⟶ (1 : EInt) := homOfLE (by simp)
private abbrev f₁₂ : (1 : EInt) ⟶ (2 : EInt) := homOfLE (by simp)
private abbrev «f₂∞» : (2 : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
private abbrev «f₁∞» : (1 : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
private abbrev «f₀∞» : (0 : EInt) ⟶ (⊤ : EInt) := homOfLE le_top

-- Fully typed local notation keeps the same private interval arrows in exported types.
local notation "f₀₁" =>
  (show (0 : EInt) ⟶ (1 : EInt) from by exact «f₀₁»)
local notation "f₁₂" =>
  (show (1 : EInt) ⟶ (2 : EInt) from by exact «f₁₂»)
local notation "f₂∞" =>
  (show (2 : EInt) ⟶ (⊤ : EInt) from by exact «f₂∞»)
local notation "f₁∞" =>
  (show (1 : EInt) ⟶ (⊤ : EInt) from by exact «f₁∞»)
local notation "f₀∞" =>
  (show (0 : EInt) ⟶ (⊤ : EInt) from by exact «f₀∞»)

/-- The native page-two identification on the horizontal axis. -/
noncomputable def fiveTermHorizontalPageIso (p : ℕ) :
    ((X.spectralSequence coreE₂Cohomological).page 2).X (p, 0) ≅
      (X.H (p : ℤ)).obj (mk₁ f₀₁) :=
  X.spectralSequenceFirstPageXIso coreE₂Cohomological (p, 0)
    0 1 (by rfl) (by rfl) p (by simp)

/-- The native page-two identification at `(0, 1)`. -/
noncomputable def fiveTermVerticalPageIso :
    ((X.spectralSequence coreE₂Cohomological).page 2).X (0, 1) ≅
      (X.H 1).obj (mk₁ f₁₂) :=
  X.spectralSequenceFirstPageXIso coreE₂Cohomological (0, 1)
    1 2 (by rfl) (by rfl) 1 (by simp)

private noncomputable def tailInclusion :
    (X.H 1).obj (mk₁ f₁₂) ⟶ (X.H 1).obj (mk₁ f₁∞) :=
  (X.H 1).map (twoδ₂Toδ₁ f₁₂ f₂∞ f₁∞ (Subsingleton.elim _ _))

private instance tailInclusion_isIso : IsIso (tailInclusion X) := by
  have hz₀ : IsZero ((X.H 0).obj (mk₁ f₂∞)) :=
    X.isZero₂_of_isFirstQuadrant 2 ⊤ le_top 0 (by decide)
  have hz₁ : IsZero ((X.H 1).obj (mk₁ f₂∞)) :=
    X.isZero₂_of_isFirstQuadrant 2 ⊤ le_top 1 (by decide)
  letI : Mono (tailInclusion X) :=
    (X.exact₁ f₁₂ f₂∞ f₁∞ (Subsingleton.elim _ _) 0 1 rfl).mono_g
      (hz₀.eq_of_src _ _)
  letI : Epi (tailInclusion X) :=
    (X.exact₂ f₁₂ f₂∞ f₁∞ (Subsingleton.elim _ _) 1).epi_f
      (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In degree one, first-quadrant vanishing makes `[1,2) → [1,⊤)` an
isomorphism. The forward map is the native interval inclusion. -/
noncomputable def fiveTermTailIso :
    (X.H 1).obj (mk₁ f₁₂) ≅ (X.H 1).obj (mk₁ f₁∞) :=
  by exact asIso (tailInclusion X)

/-- The abutment object in total degree `n`, read on the full nonnegative
interval. For a derived truncation spectral object this is the cohomology of
the derived object, rather than an independently chosen abutment. -/
noncomputable abbrev fiveTermAbutment (n : ℤ) :=
  (X.H n).obj (mk₁ f₀∞)

/-- The horizontal edge in total degree `p`. -/
noncomputable def fiveTermHorizontalEdge (p : ℕ) :
    ((X.spectralSequence coreE₂Cohomological).page 2).X (p, 0) ⟶
      X.fiveTermAbutment p :=
  (X.fiveTermHorizontalPageIso p).hom ≫
    (X.H (p : ℤ)).map (twoδ₂Toδ₁ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _))

/-- The vertical edge in total degree one. -/
noncomputable def fiveTermVerticalEdge :
    X.fiveTermAbutment 1 ⟶
      ((X.spectralSequence coreE₂Cohomological).page 2).X (0, 1) :=
  (X.H 1).map (twoδ₁Toδ₀ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _)) ≫
    (X.fiveTermTailIso).inv ≫ (X.fiveTermVerticalPageIso).inv

/-- The transgression is the actual page-two differential. -/
noncomputable def fiveTermTransgression :
    ((X.spectralSequence coreE₂Cohomological).page 2).X (0, 1) ⟶
      ((X.spectralSequence coreE₂Cohomological).page 2).X (2, 0) :=
  ((X.spectralSequence coreE₂Cohomological).page 2).d (0, 1) (2, 0)

/-- The page-two transgression is the spectral-object connecting morphism
for the adjacent intervals `[0,1)` and `[1,2)`. -/
theorem fiveTermTransgression_eq :
    X.fiveTermTransgression =
      (X.fiveTermVerticalPageIso).hom ≫ X.δ f₀₁ f₁₂ 1 2 rfl ≫
        (X.fiveTermHorizontalPageIso 2).inv := by
  simpa only [fiveTermTransgression, fiveTermVerticalPageIso,
    fiveTermHorizontalPageIso] using
    X.spectralSequence_first_page_d_eq coreE₂Cohomological (0, 1) (2, 0)
      (by decide)
      0 1 2 (by rfl) (by rfl) (by rfl) 1 2 (by simp) rfl

private theorem tailInclusion_comp_δ :
    (X.fiveTermTailIso).hom ≫ X.δ f₀₁ f₁∞ 1 2 rfl =
      X.δ f₀₁ f₁₂ 1 2 rfl := by
  simpa only [fiveTermTailIso, asIso_hom, tailInclusion, Functor.map_id,
    Category.comp_id] using
    X.δ_naturality f₀₁ f₁₂ f₀₁ f₁∞ (𝟙 _)
      (twoδ₂Toδ₁ f₁₂ f₂∞ f₁∞ (Subsingleton.elim _ _)) 1 2
      (by rfl) rfl

/-- The actual page-two differential agrees with the connecting morphism
in the abutment's long exact sequence, after the canonical tail comparison. -/
theorem fiveTermVerticalPageIso_inv_comp_transgression :
    (X.fiveTermTailIso).inv ≫ (X.fiveTermVerticalPageIso).inv ≫
      X.fiveTermTransgression =
        X.δ f₀₁ f₁∞ 1 2 rfl ≫ (X.fiveTermHorizontalPageIso 2).inv := by
  rw [X.fiveTermTransgression_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← X.tailInclusion_comp_δ]
  simp

/-- The usual five-term sequence, with its edges and differential from the
native first-quadrant spectral sequence. -/
noncomputable def fiveTermSequence : ComposableArrows C 4 :=
  mk₄ (X.fiveTermHorizontalEdge 1) X.fiveTermVerticalEdge
    X.fiveTermTransgression (X.fiveTermHorizontalEdge 2)

private noncomputable def rawFiveTermSequence : ComposableArrows C 4 :=
  mk₄ ((X.H 1).map (twoδ₂Toδ₁ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _)))
    ((X.H 1).map (twoδ₁Toδ₀ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _)))
    (X.δ f₀₁ f₁∞ 1 2 rfl)
    ((X.H 2).map (twoδ₂Toδ₁ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _)))

private noncomputable def fiveTermSequenceIso :
    X.rawFiveTermSequence ≅ X.fiveTermSequence := by
  refine ComposableArrows.isoMk₄ (X.fiveTermHorizontalPageIso 1).symm
    (Iso.refl _) ((X.fiveTermTailIso).symm ≪≫ (X.fiveTermVerticalPageIso).symm)
    (X.fiveTermHorizontalPageIso 2).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [rawFiveTermSequence, fiveTermSequence, fiveTermHorizontalEdge]
  · simp [rawFiveTermSequence, fiveTermSequence, fiveTermVerticalEdge]
  · simpa [rawFiveTermSequence, fiveTermSequence, Category.assoc] using
      (X.fiveTermVerticalPageIso_inv_comp_transgression).symm
  · simp [rawFiveTermSequence, fiveTermSequence, fiveTermHorizontalEdge]

/-- Exactness of the five-term sequence is derived from the long exact
sequence of this spectral object. -/
theorem fiveTermSequence_exact : X.fiveTermSequence.Exact := by
  have hraw : X.rawFiveTermSequence.Exact := by
    exact (X.composableArrows₅_exact f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _) 1 2 rfl).δlast
  exact ComposableArrows.exact_of_iso (X.fiveTermSequenceIso) hraw

/-- The first horizontal edge is injective, so the five-term sequence
starts with `0 → E₂^(1,0)`. -/
instance fiveTermHorizontalEdge_one_mono : Mono (X.fiveTermHorizontalEdge 1) := by
  have hz : IsZero ((X.H 0).obj (mk₁ f₁∞)) :=
    X.isZero₂_of_isFirstQuadrant 1 ⊤ le_top 0 (by decide)
  letI : Mono ((X.H 1).map
      (twoδ₂Toδ₁ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _))) :=
    (X.exact₁ f₀₁ f₁∞ f₀∞ (Subsingleton.elim _ _) 0 1 rfl).mono_g
      (hz.eq_of_src _ _)
  dsimp only [fiveTermHorizontalEdge]
  infer_instance

private abbrev degreeArrow (n : ℕ) : ((n : ℤ) : EInt) ⟶ (((n : ℤ) + 1) : EInt) :=
  homOfLE (by
    simpa only [WithBotTop.coe_le_coe] using
      (show (n : ℤ) ≤ (n : ℤ) + 1 from by omega))
private abbrev upperTailArrow (n : ℕ) : (((n : ℤ) + 1) : EInt) ⟶ (⊤ : EInt) :=
  homOfLE le_top
private abbrev tailArrow (n : ℕ) : ((n : ℤ) : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
private abbrev zeroDegreeArrow (n : ℕ) : (0 : EInt) ⟶ ((n : ℤ) : EInt) :=
  homOfLE (by
    simpa only [WithBotTop.coe_le_coe] using
      (show (0 : ℤ) ≤ (n : ℤ) from by omega))

local notation "degreeArrow" =>
  (fun n : ℕ => (show ((n : ℤ) : EInt) ⟶ (((n : ℤ) + 1) : EInt) from by
    exact «degreeArrow» n))
local notation "upperTailArrow" =>
  (fun n : ℕ => (show (((n : ℤ) + 1) : EInt) ⟶ (⊤ : EInt) from by
    exact «upperTailArrow» n))
local notation "tailArrow" =>
  (fun n : ℕ => (show ((n : ℤ) : EInt) ⟶ (⊤ : EInt) from by
    exact «tailArrow» n))
local notation "zeroDegreeArrow" =>
  (fun n : ℕ => (show (0 : EInt) ⟶ ((n : ℤ) : EInt) from by
    exact «zeroDegreeArrow» n))

private noncomputable def cohomologicalTailMap (n : ℕ) :
    (X.H n).obj (mk₁ (degreeArrow n)) ⟶ (X.H n).obj (mk₁ (tailArrow n)) :=
  (X.H n).map
    (twoδ₂Toδ₁ (degreeArrow n) (upperTailArrow n) (tailArrow n) (Subsingleton.elim _ _))

private instance cohomologicalTailMap_isIso (n : ℕ) :
    IsIso (X.cohomologicalTailMap n) := by
  have hz₀ : IsZero ((X.H (n - 1 : ℤ)).obj (mk₁ (upperTailArrow n))) :=
    X.isZero₂_of_isFirstQuadrant ((n : ℤ) + 1) ⊤ le_top (n - 1) (by
      simpa only [WithBotTop.coe_lt_coe] using
        (show (n : ℤ) - 1 < (n : ℤ) + 1 from by omega))
  have hz₁ : IsZero ((X.H (n : ℤ)).obj (mk₁ (upperTailArrow n))) :=
    X.isZero₂_of_isFirstQuadrant ((n : ℤ) + 1) ⊤ le_top n (by
      simpa only [WithBotTop.coe_lt_coe] using
        (show (n : ℤ) < (n : ℤ) + 1 from by omega))
  letI : Mono (X.cohomologicalTailMap n) :=
    (X.exact₁ (degreeArrow n) (upperTailArrow n) (tailArrow n) (Subsingleton.elim _ _)
      (n - 1) n (by omega)).mono_g (hz₀.eq_of_src _ _)
  letI : Epi (X.cohomologicalTailMap n) :=
    (X.exact₂ (degreeArrow n) (upperTailArrow n) (tailArrow n)
      (Subsingleton.elim _ _) n).epi_f (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The actual page-two presentation on the column-zero axis. -/
noncomputable def cohomologicalVerticalPageIso (n : ℕ) :
    ((X.spectralSequence coreE₂Cohomological).page 2).X (0, n) ≅
      (X.H n).obj (mk₁ (degreeArrow n)) :=
  X.spectralSequenceFirstPageXIso coreE₂Cohomological
    (0, (n : ℤ)) n ((n : ℤ) + 1) (by rfl) (by rfl) n (by simp)

/-- First-quadrant vanishing earns the tail comparison in every
nonnegative degree, using the actual interval inclusion as its forward map. -/
noncomputable def cohomologicalTailIso (n : ℕ) :
    (X.H n).obj (mk₁ (degreeArrow n)) ≅ (X.H n).obj (mk₁ (tailArrow n)) :=
  by exact asIso (X.cohomologicalTailMap n)

/-- The column-zero interval edge for the same native spectral sequence
in every nonnegative total degree. -/
noncomputable def cohomologicalVerticalEdge (n : ℕ) :
    X.fiveTermAbutment n ⟶ ((X.spectralSequence coreE₂Cohomological).page 2).X (0, n) :=
  (X.H n).map (twoδ₁Toδ₀ (zeroDegreeArrow n) (tailArrow n) f₀∞
    (Subsingleton.elim _ _)) ≫
      (X.cohomologicalTailIso n).inv ≫ (X.cohomologicalVerticalPageIso n).inv

/-- The all-degree edge specializes to the degree-one edge already used
by this spectral object's five-term sequence. -/
theorem cohomologicalVerticalEdge_one :
    X.cohomologicalVerticalEdge 1 = X.fiveTermVerticalEdge := rfl

end CategoryTheory.Abelian.SpectralObject
