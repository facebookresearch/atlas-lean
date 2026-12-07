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

public import MathlibExt.Algebra.Homology.SpectralObject.PageEndpointComparison
public import MathlibExt.Algebra.Homology.FilteredDGPairing.EndpointWindowProduct

/-!
# Actual cochain classes in finite pages and endpoint windows

The cohomology of the piece `F_a` maps to a finite page by the actual
quotient `F_a ⟶ F_a/F_{a-r}` and the native relative-cohomology edge.
It maps to the endpoint interval through its canonical image in total
cohomology and the native image-to-window projection.

When the bottom cochain object is zero, the bottom quotient identifies
its cohomology with `Hⁿ(F_a)`. The original quotient-projection equation
then joins these two maps under the earned endpoint-padding comparison.
The only stabilization premises are the stated omitted-interval
vanishings in degrees `n+1` and `n-1`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native quotient map from a bottom interval to a finite lower interval. -/
abbrev bottomToFiniteQuotient (J : EInt ⥤ CochainComplex C ℤ)
    (l a : ℤ) (hla : l ≤ a) : bottomQuotient J (a : EInt) ⟶ intervalComplex J l a hla :=
  (intervalQuotientFunctor J).map
    (homMk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (l : EInt))) (𝟙 (a : EInt))
      (by subsingleton))

/-- The interval quotient map computes on the original cochain representative. -/
@[reassoc]
theorem bottomToFiniteQuotient_projection (J : EInt ⥤ CochainComplex C ℤ)
    (l a : ℤ) (hla : l ≤ a) :
    cokernel.π (J.map (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt)))) ≫
        bottomToFiniteQuotient J l a hla = intervalComplexπ J l a hla := by
  change cokernel.π _ ≫ cokernel.map _ _ _ (J.map (𝟙 (a : EInt))) _ = _
  rw [cokernel.map, cokernel.π_desc, J.map_id, Category.id_comp]

/-- The earned bottom-quotient isomorphism commutes with the actual finite quotient projection. -/
@[reassoc]
theorem bottomQuotientIso_finiteQuotient (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (l a : ℤ) (hla : l ≤ a) :
    (bottomQuotientIso J hbot (a : EInt)).hom ≫ intervalComplexπ J l a hla =
      bottomToFiniteQuotient J l a hla := by
  apply (cancel_epi (cokernel.π (J.map (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt)))))).1
  rw [← Category.assoc, bottomQuotientIso_projection, Category.id_comp,
    bottomToFiniteQuotient_projection]

/-- The cohomology comparison retains the literal original finite-interval quotient map. -/
@[reassoc]
theorem bottomCohomologyIso_finiteQuotient (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (n l a : ℤ) (hla : l ≤ a) :
    (bottomCohomologyIso J hbot n (a : EInt)).hom ≫
        HomologicalComplex.homologyMap (intervalComplexπ J l a hla) n =
      HomologicalComplex.homologyMap (bottomToFiniteQuotient J l a hla) n := by
  change HomologicalComplex.homologyMap (bottomQuotientIso J hbot (a : EInt)).hom n ≫
    HomologicalComplex.homologyMap (intervalComplexπ J l a hla) n = _
  rw [← HomologicalComplex.homologyMap_comp, bottomQuotientIso_finiteQuotient]

/-- Original finite-piece cohomology classes mapped into the actual native page term. -/
def cohomologyToPageAt (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    (J.obj (a : EInt)).homology n ⟶
      (((ofMonicComplexDiagram J hJ).skeletalSpectralSequence).page r).X pq :=
  HomologicalComplex.homologyMap (intervalComplexπ J (a - r) a (by omega)) n ≫
    PairingEdges.intervalToPageAt (ofMonicComplexDiagram J hJ) r hr pq n a hn ha

/-- Original finite-piece cohomology classes mapped into the actual native endpoint interval. -/
def cohomologyToEndpointAt (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (J.obj (a : EInt)).homology n ⟶
      (ofMonicComplexDiagram J hJ).stableIntervalObj n
        (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) :=
  Abelian.factorThruImage (cohomologyToTotal J n a) ≫
    (endpointImageIso J hJ hbot n a).inv ≫
    (ofMonicComplexDiagram J hJ).stableIntervalImageToStable n
      (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp)

/-- Original finite cohomology representatives agree under the endpoint image comparison. -/
@[reassoc]
theorem endpointStepToImage_coordinate (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (ofMonicComplexDiagram J hJ).stableIntervalStepToImage n (a : EInt) ≫
        (endpointImageIso J hJ hbot n a).hom =
      (bottomCohomologyIso J hbot n (a : EInt)).hom ≫
        Abelian.factorThruImage (cohomologyToTotal J n a) := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J n a))).1
  rw [Category.assoc, endpointImageIso_inclusion, ← Category.assoc,
    Limits.image.fac, endpointStep_toTotal, Category.assoc, Abelian.image.fac]

/-- Bottom-quotient cohomology gives the literal endpoint representative under its original chart. -/
@[reassoc]
theorem bottomCohomologyIso_endpoint (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (bottomCohomologyIso J hbot n (a : EInt)).hom ≫ cohomologyToEndpointAt J hJ hbot n a =
      (ofMonicComplexDiagram J hJ).stableIntervalStepToStable n
        (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
  dsimp only [cohomologyToEndpointAt]
  rw [← Category.assoc, ← endpointStepToImage_coordinate, Category.assoc,
    Iso.hom_inv_id_assoc,
    CategoryTheory.Abelian.SpectralObject.stableIntervalStepToImage_comp_imageToStable]

/-- Bottom-quotient cohomology gives the literal finite-page representative under its original chart. -/
@[reassoc]
theorem bottomCohomologyIso_page (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    (bottomCohomologyIso J hbot n (a : EInt)).hom ≫ cohomologyToPageAt J hJ r hr pq n a hn ha =
      (ofMonicComplexDiagram J hJ).endpointStepToPageAt r hr pq n a hn ha := by
  dsimp only [cohomologyToPageAt]
  rw [← Category.assoc, bottomCohomologyIso_finiteQuotient]
  rfl

/-- The actual cochain class maps agree under the earned finite-page endpoint comparison. -/
@[reassoc]
theorem cohomologyToPageAt_endpoint (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero (((ofMonicComplexDiagram J hJ).H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero (((ofMonicComplexDiagram J hJ).H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    cohomologyToPageAt J hJ r hr pq n a hn ha ≫
        ((ofMonicComplexDiagram J hJ).pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom =
      cohomologyToEndpointAt J hJ hbot n a := by
  apply (cancel_epi (bottomCohomologyIso J hbot n (a : EInt)).hom).1
  rw [← Category.assoc, bottomCohomologyIso_page,
    CategoryTheory.Abelian.SpectralObject.endpointStepToPageAt_comparison,
    ← bottomCohomologyIso_endpoint]

/-- Original finite-piece cohomology maps epically to the endpoint interval. -/
theorem cohomologyToEndpointAt_epi (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) : Epi (cohomologyToEndpointAt J hJ hbot n a) := by
  have : Epi ((bottomCohomologyIso J hbot n (a : EInt)).hom ≫
      cohomologyToEndpointAt J hJ hbot n a) := by
    rw [bottomCohomologyIso_endpoint]
    infer_instance
  exact epi_of_epi (bottomCohomologyIso J hbot n (a : EInt)).hom _

/-- The omitted-interval bounds make the original finite cohomology-to-page map epic. -/
theorem cohomologyToPageAt_epi (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero (((ofMonicComplexDiagram J hJ).H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero (((ofMonicComplexDiagram J hJ).H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    Epi (cohomologyToPageAt J hJ r hr pq n a hn ha) := by
  have : Epi (cohomologyToPageAt J hJ r hr pq n a hn ha ≫
      ((ofMonicComplexDiagram J hJ).pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom) := by
    rw [cohomologyToPageAt_endpoint]
    exact cohomologyToEndpointAt_epi J hJ hbot n a
  exact epi_of_epi _
    ((ofMonicComplexDiagram J hJ).pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom

end HomologicalComplex.DGCochainPairing.Filtered
