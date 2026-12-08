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

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedTermHomology
public import MathlibExt.Algebra.Homology.FilteredDGPairing.StabilizedPageProduct

/-!
# Native page-homology and successor products at stabilized terms

The existing native page homology product is the descent of the page
cycle product. Under the original endpoint bounds, the actual
term-to-homology comparison carries the native page product to this
descended homology product. The proof tests the two actual cycle
inclusions and uses their original product and projection equations.

The existing native homology-successor product equation then gives
compatibility of the actual term successor maps. No multiplication
law on a page, homology object or successor is assumed as input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject.IntervalPairing

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  {X Y Z : SpectralObject C EInt} (P : IntervalPairing X Y Z)

private instance tensorLeft_preservesEpimorphisms (A : C) :
    (tensorLeft A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft A)

private instance tensorRight_preservesEpimorphisms (A : C) :
    (tensorRight A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight A)

/-- The actual native term-to-homology comparisons carry the page product to its native homology descent. -/
@[reassoc]
theorem pagePair_termHomology (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq'.1 + pq'.2) (-pq'.1) r)
    (bnY : PageEndpointBounds Y (pq'.1 + pq'.2) (-pq'.1) (r + 1))
    (brZ : PageEndpointBounds Z ((pq + pq').1 + (pq + pq').2) (-(pq + pq').1) r)
    (bnZ : PageEndpointBounds Z ((pq + pq').1 + (pq + pq').2) (-(pq + pq').1) (r + 1)) :
    ((X.termHomologyIso r hr pq brX bnX).hom ⊗ₘ
      (Y.termHomologyIso r hr pq' brY bnY).hom) ≫ P.pageHomologyPair r hr pq pq' =
      P.pagePair r hr pq pq' ≫ (Z.termHomologyIso r hr (pq + pq') brZ bnZ).hom := by
  letI := X.page_iCycles_isIso r hr pq brX bnX
  letI := Y.page_iCycles_isIso r hr pq' brY bnY
  letI : Epi (((X.skeletalSpectralSequence).page r).iCycles pq ⊗ₘ
      ((Y.skeletalSpectralSequence).page r).iCycles pq') := epi_tensorHom_of_preservesEpimorphisms
  apply (cancel_epi (((X.skeletalSpectralSequence).page r).iCycles pq ⊗ₘ
    ((Y.skeletalSpectralSequence).page r).iCycles pq')).1
  rw [tensorHom_comp_tensorHom_assoc, X.iCycles_termHomologyIso, Y.iCycles_termHomologyIso,
    P.pageHomologyPair_π, ← Category.assoc, ← P.pageCyclesPair_i,
    Category.assoc, Z.iCycles_termHomologyIso]

/-- The actual native homology-successor term maps commute with the native page products. -/
@[reassoc]
theorem pagePair_nativeSuccessor (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq'.1 + pq'.2) (-pq'.1) r)
    (bnY : PageEndpointBounds Y (pq'.1 + pq'.2) (-pq'.1) (r + 1))
    (brZ : PageEndpointBounds Z ((pq + pq').1 + (pq + pq').2) (-(pq + pq').1) r)
    (bnZ : PageEndpointBounds Z ((pq + pq').1 + (pq + pq').2) (-(pq + pq').1) (r + 1)) :
    ((X.nativeSuccessorIso r hr pq brX bnX).hom ⊗ₘ
      (Y.nativeSuccessorIso r hr pq' brY bnY).hom) ≫ P.pagePair (r + 1) (by omega) pq pq' =
      P.pagePair r hr pq pq' ≫ (Z.nativeSuccessorIso r hr (pq + pq') brZ bnZ).hom := by
  rw [← X.termHomologyIso_successor r hr pq brX bnX,
    ← Y.termHomologyIso_successor r hr pq' brY bnY,
    ← Z.termHomologyIso_successor r hr (pq + pq') brZ bnZ]
  simp only [Iso.trans_hom]
  rw [← tensorHom_comp_tensorHom_assoc, ← P.pagePair_successor,
    ← Category.assoc, P.pagePair_termHomology r hr pq pq' brX bnX brY bnY brZ bnZ,
    Category.assoc]

end CategoryTheory.Abelian.SpectralObject.IntervalPairing
