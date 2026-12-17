/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FiniteStablePageAbutment
public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteIndexInfinity
import Mathlib.Tactic

/-!
# Infinity grades of finite spectral objects

The finite cohomological recipe on Fin(l+1) has no possible differential
once r is at least l+2. Starting there, the existing infinity construction
identifies its actual intersection of cycles and supremum of boundaries
with the stable page. The existing starting-page comparison returns to
the original sequence, giving its genuine infinity term as an abutment
grade. The abutment is the full-interval cohomology object of the given
spectral object.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.SpectralSequence

universe u v

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {l : ℕ} (Y : SpectralObject C (Fin (l + 1)))

/-- **Vanishing differentials after the finite bound.** For the cohomological recipe
on $\mathrm{Fin}(l+1)$, every differential is zero when $r\ge l+2$: a nonzero arrow
would move its second index outside $\mathrm{Fin}(l)$.

Source: derived here. -/
theorem finiteStablePage_d_eq_zero (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (i j : ℤ × Fin l) :
    ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page r
      (by omega)).d i j = 0 :=
  finiteIndexPage_d_eq_zero _ r hr i j

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- **Genuine infinity as the finite stable page.** The infinity term of the original
finite-recipe sequence is canonically its page $l+2$. This uses the actual infinity
construction and its starting-page isomorphism, with differential vanishing proved
from the finite index shape.

Source: derived here. -/
def finiteInfinityStablePageIso (p : ℤ) (q : Fin l) :
    nativeInfinityPage
        (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)) (p, q) ≅
      ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page
        (2 + (l : ℤ)) (by omega)).X (p, q) :=
  finiteIndexStableInfinityIso _ (p, q)

/-- **Infinity grade of the full interval.** For a finite spectral object, its genuine
infinity term at $(p,q)$ is the adjacent grade of the image filtration on
$H_Y^{p+q}(\bot,\top)$.

Source: derived here. -/
def finiteInfinityGradeIso (p : ℤ) (q : Fin l) :
    nativeInfinityPage
        (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)) (p, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (Y.abutmentImageFilteredObject (p + q.val)) :=
  Y.finiteInfinityStablePageIso p q ≪≫
    Y.finiteStablePageGradeIso (2 + (l : ℤ)) (by omega) p q

/-- **Infinity grades in one total degree.** The terms at $(n-q,q)$ are grades of
the single finite filtration on $H_Y^n(\bot,\top)$.

Source: derived here. -/
def finiteInfinityTotalDegreeGradeIso (n : ℤ) (q : Fin l) :
    nativeInfinityPage
        (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l))
        (n - q.val, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (Y.abutmentImageFilteredObject n) := by
  simpa only [sub_add_cancel] using Y.finiteInfinityGradeIso (n - q.val) q

/-- **Image reader into genuine infinity.** The upper image at $q+1$ descends through
the stable page to the original infinity term.

Source: derived here. -/
def finiteInfinityImageReader (p : ℤ) (q : Fin l) :
    (Y.abutmentImageFilteredObject (p + q.val)).filtration.obj q.succ ⟶
      nativeInfinityPage
        (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)) (p, q) :=
  Y.finiteStableImageToPage (2 + (l : ℤ)) (by omega) p q ≫
    (Y.finiteInfinityStablePageIso p q).inv

/-- **Infinity reader as the grade quotient.** After the infinity-to-grade comparison,
the image reader is the canonical cokernel projection of the adjacent image transition.

Source: derived here. -/
@[reassoc]
theorem finiteInfinityImageReader_grade (p : ℤ) (q : Fin l) :
    Y.finiteInfinityImageReader p q ≫ (Y.finiteInfinityGradeIso p q).hom =
      cokernel.π ((Y.abutmentImageFilteredObject (p + q.val)).filtration.diagram.map
        (homOfLE (finitePage_adjacentCut q))) := by
  simp only [finiteInfinityImageReader, finiteInfinityGradeIso, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact Y.finiteStableImageToPage_grade (2 + (l : ℤ)) (by omega) p q

/-- **Surjective infinity reader.** The upper image surjects onto the genuine infinity
term, because its composite with the grade isomorphism is the cokernel projection.

Source: derived here. -/
instance finiteInfinityImageReader_epi (p : ℤ) (q : Fin l) :
    Epi (Y.finiteInfinityImageReader p q) := by
  have h : Y.finiteInfinityImageReader p q =
      cokernel.π ((Y.abutmentImageFilteredObject (p + q.val)).filtration.diagram.map
        (homOfLE (finitePage_adjacentCut q))) ≫ (Y.finiteInfinityGradeIso p q).inv := by
    apply (cancel_mono (Y.finiteInfinityGradeIso p q).hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      Y.finiteInfinityImageReader_grade p q
  rw [h]
  infer_instance

end Infinity

end CategoryTheory.Abelian.SpectralObject
