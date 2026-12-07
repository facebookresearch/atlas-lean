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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.FiniteWindowCohomology

/-!
# Coefficient-map naturality of the finite-page endpoint comparison

The original map of monomorphic cochain diagrams acts on quotient
cohomology, native page terms and endpoint intervals. The cohomology
class maps commute with these actions by the literal quotient and
image-factorization equations.

At a stabilized term, the original cohomology-to-page map is epic.
Its two coefficient squares therefore prove naturality of the actual
page-to-endpoint comparison. The omitted-interval vanishings remain
explicit for both cochain diagrams.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Original finite cohomology classes commute with the actual native page coefficient map. -/
@[reassoc]
theorem cohomologyToPageAt_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    HomologicalComplex.homologyMap (η.app (a : EInt)) n ≫
        cohomologyToPageAt J' hJ' r hr pq n a hn ha =
      cohomologyToPageAt J hJ r hr pq n a hn ha ≫
        ((ofMonicComplexDiagramMap hJ hJ' η).spectralSequencePageMap skeletalPageCore r hr).f pq := by
  have hπ : HomologicalComplex.homologyMap (η.app (a : EInt)) n ≫
      HomologicalComplex.homologyMap (intervalComplexπ J' (a - r) a (by omega)) n =
    HomologicalComplex.homologyMap (intervalComplexπ J (a - r) a (by omega)) n ≫
      HomologicalComplex.homologyMap (quotientMap η (a - r) a (by omega)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f n)
      (quotientMap_projection η (a - r) a (by omega)).symm
  dsimp only [cohomologyToPageAt]
  rw [← Category.assoc, hπ, Category.assoc]
  change HomologicalComplex.homologyMap (intervalComplexπ J (a - r) a (by omega)) n ≫
      Hom.intervalComponent (ofMonicComplexDiagramMap hJ hJ' η) n (a - r) a (by omega) ≫
      PairingEdges.intervalToPageAt (ofMonicComplexDiagram J' hJ') r hr pq n a hn ha = _
  rw [← PairingEdges.intervalToPageAt_naturality, ← Category.assoc]

/-- Original finite cohomology classes commute with the actual native endpoint coefficient map. -/
@[reassoc]
theorem cohomologyToEndpointAt_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥)) (n a : ℤ) :
    HomologicalComplex.homologyMap (η.app (a : EInt)) n ≫
        cohomologyToEndpointAt J' hJ' hbot' n a =
      cohomologyToEndpointAt J hJ hbot n a ≫
        (ofMonicComplexDiagramMap hJ hJ' η).stableIntervalMap n
          (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
  let φ := ofMonicComplexDiagramMap hJ hJ' η
  have hi : cohomologyImageMap η n a ≫ (endpointImageIso J' hJ' hbot' n a).inv =
      (endpointImageIso J hJ hbot n a).inv ≫ φ.stableIntervalImageMap n (a : EInt) := by
    apply (cancel_mono (endpointImageIso J' hJ' hbot' n a).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      endpointImageIso_coefficient, Iso.inv_hom_id_assoc]
  dsimp only [cohomologyToEndpointAt]
  calc
    _ = (Abelian.factorThruImage (cohomologyToTotal J n a) ≫ cohomologyImageMap η n a) ≫
        (endpointImageIso J' hJ' hbot' n a).inv ≫
        (ofMonicComplexDiagram J' hJ').stableIntervalImageToStable n
          (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
      rw [← Category.assoc, ← cohomologyImageMap_representatives]
    _ = Abelian.factorThruImage (cohomologyToTotal J n a) ≫
        (endpointImageIso J hJ hbot n a).inv ≫ φ.stableIntervalImageMap n (a : EInt) ≫
        (ofMonicComplexDiagram J' hJ').stableIntervalImageToStable n
          (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
      rw [Category.assoc, ← Category.assoc (cohomologyImageMap η n a), hi, Category.assoc]
    _ = _ := by
      rw [← φ.stableIntervalImageToStable_naturality]
      simp only [Category.assoc]

/-- The actual finite-page endpoint comparison is natural in the original filtered cochain map. -/
@[reassoc]
theorem pageEndpointIsoAt_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥))
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero (((ofMonicComplexDiagram J hJ).H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero (((ofMonicComplexDiagram J hJ).H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleft' : IsZero (((ofMonicComplexDiagram J' hJ').H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright' : IsZero (((ofMonicComplexDiagram J' hJ').H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    ((ofMonicComplexDiagramMap hJ hJ' η).spectralSequencePageMap skeletalPageCore r hr).f pq ≫
        ((ofMonicComplexDiagram J' hJ').pageEndpointIsoAt r hr pq n a hn ha hleft' hright').hom =
      ((ofMonicComplexDiagram J hJ).pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom ≫
        (ofMonicComplexDiagramMap hJ hJ' η).stableIntervalMap n
          (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
  letI := cohomologyToPageAt_epi J hJ hbot r hr pq n a hn ha hleft hright
  apply (cancel_epi (cohomologyToPageAt J hJ r hr pq n a hn ha)).1
  rw [← Category.assoc, ← cohomologyToPageAt_coefficient, Category.assoc,
    cohomologyToPageAt_endpoint J' hJ' hbot' r hr pq n a hn ha hleft' hright',
    cohomologyToEndpointAt_coefficient, ← cohomologyToPageAt_endpoint J hJ hbot r hr pq n a hn ha hleft hright,
    Category.assoc]

end HomologicalComplex.DGCochainPairing.Filtered
