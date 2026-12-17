/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageFiltration
import Mathlib.Tactic

/-!
# Finite-index spectral pages and their abutment grades

For a spectral object on Fin(l+1), Mathlib's finite cohomological recipe
has bottom and top outer cuts once r is at least l+2. Its page term is
therefore the stable interval for the two adjacent inner cuts, and hence
the grade of the image filtration on the full-interval cohomology object.
The full interval is fixed by the spectral object; no abutment comparison
or convergence premise is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {l : ℕ} (Y : SpectralObject C (Fin (l + 1)))

/-- **Lower cut of a finite stable page.** For $r\ge l+2$, the lower outer cut of
Mathlib's finite cohomological spectral-sequence recipe is the bottom index.

Source: derived here. -/
theorem finitePage_lowerCut_eq_bot (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (p : ℤ) (q : Fin l) :
    (SpectralObject.coreE₂CohomologicalFin l).i₀ r (p, q) (by omega) =
      (⊥ : Fin (l + 1)) := by
  apply Fin.ext
  change (((q.val : ℤ) - (r - 2)).toNat) = 0
  have hq : (q.val : ℤ) < l := by exact_mod_cast q.isLt
  omega

/-- **Upper cut of a finite stable page.** Under the same bound, the upper outer cut
is the top index.

Source: derived here. -/
theorem finitePage_upperCut_eq_top (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (p : ℤ) (q : Fin l) :
    (SpectralObject.coreE₂CohomologicalFin l).i₃ r (p, q) (by omega) =
      (⊤ : Fin (l + 1)) := by
  change Fin.clamp ((q.val : ℤ) + (r - 1)).toNat l = (⊤ : Fin (l + 1))
  rw [Fin.clamp_eq_last _ _ (by omega)]
  rfl

/-- **Adjacent finite filtration cuts.** The inner cuts associated to $q\in\mathrm{Fin}(l)$
are $q$ and $q+1$ in $\mathrm{Fin}(l+1)$.

Source: derived here. -/
def finitePage_adjacentCut (q : Fin l) : q.castSucc ≤ q.succ := by
  change q.val ≤ q.val + 1
  omega

/-- **Finite page term as a stable spectral interval.** Let $Y$ be a spectral object
on $\mathrm{Fin}(l+1)$ in an abelian category. For $r\ge l+2$, its finite-recipe page term
at $(p,q)$ is canonically the stable interval with adjacent cuts $q,q+1$, in degree $p+q$.

Source: derived here. -/
def finiteStablePageIntervalIso (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (p : ℤ) (q : Fin l) :
    ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page r).X (p, q) ≅
      Y.stableIntervalObj (p + q.val) (finitePage_adjacentCut q) := by
  let n : ℤ := p + q.val
  have e := Y.spectralSequencePageXIso
    (SpectralObject.coreE₂CohomologicalFin l) r (by omega) (p, q)
    (⊥ : Fin (l + 1)) q.castSucc q.succ (⊤ : Fin (l + 1))
    (finitePage_lowerCut_eq_bot r hr p q).symm rfl rfl
    (finitePage_upperCut_eq_top r hr p q).symm
    (n - 1) n (n + 1) rfl (by omega) (by omega)
  simpa only [n, stableIntervalObj, stableIntervalLeft, stableIntervalMiddle,
    stableIntervalRight] using e

/-- **Finite stable page as an abutment grade.** The same page term is the cokernel
of the adjacent transition in the image filtration of $H_Y^{p+q}(\bot,\top)$.

Source: derived here. -/
def finiteStablePageGradeIso (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (p : ℤ) (q : Fin l) :
    ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page r).X (p, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (Y.abutmentImageFilteredObject (p + q.val)) :=
  Y.finiteStablePageIntervalIso r hr p q ≪≫
    Y.stableIntervalFiltrationGradeIso (p + q.val) (finitePage_adjacentCut q)

/-- **Stable grade in a fixed total degree.** On the diagonal $p+q=n$, the finite stable
page is a grade of the single filtration on $H_Y^n(\bot,\top)$.

Source: derived here. -/
def finiteStableTotalDegreeGradeIso (n r : ℤ) (hr : (l : ℤ) + 2 ≤ r) (q : Fin l) :
    ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page r).X
        (n - q.val, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (Y.abutmentImageFilteredObject n) := by
  simpa only [sub_add_cancel] using Y.finiteStablePageGradeIso r hr (n - q.val) q

/-- **Stable page quotient reader.** The image at the upper cut maps to the finite page
through the stable-interval quotient and the inverse page comparison.

Source: derived here. -/
def finiteStableImageToPage (r : ℤ) (hr : (l : ℤ) + 2 ≤ r) (p : ℤ) (q : Fin l) :
    (Y.abutmentImageFilteredObject (p + q.val)).filtration.obj q.succ ⟶
      ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)).page r).X (p, q) :=
  Y.stableIntervalImageToStable (p + q.val) (finitePage_adjacentCut q) ≫
    (Y.finiteStablePageIntervalIso r hr p q).inv

/-- **Stable-page grade projection.** The page reader followed by the grade isomorphism
is the canonical quotient of the adjacent image-filtration transition.

Source: derived here. -/
@[reassoc]
theorem finiteStableImageToPage_grade (r : ℤ) (hr : (l : ℤ) + 2 ≤ r)
    (p : ℤ) (q : Fin l) :
    Y.finiteStableImageToPage r hr p q ≫ (Y.finiteStablePageGradeIso r hr p q).hom =
      cokernel.π ((Y.abutmentImageFilteredObject (p + q.val)).filtration.diagram.map
        (homOfLE (finitePage_adjacentCut q))) := by
  simp only [finiteStableImageToPage, finiteStablePageGradeIso, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact Y.stableIntervalFiltrationGradeIso_π (p + q.val) (finitePage_adjacentCut q)

end CategoryTheory.Abelian.SpectralObject
