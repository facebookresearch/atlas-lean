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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Filtered
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.SpectralSequencePairingNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Coefficient-map naturality from DG component squares

Maps of the three filtered cochain complexes are compatible when their
total degreewise products commute. This original coefficient square
implies the tensor cochain square. Monicity then gives compatibility of
the finite-cut lifts. Naturality of quotient projections, cycle
inclusions and homology projections successively gives the interval
product square.

The existing spectral-object page descent transports that earned
interval square to every native skeletal page. No product compatibility
on intervals, cycles or pages is supplied as an extra hypothesis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ComposableArrows CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {F G H F' G' H' : EInt ⥤ CochainComplex C ℤ}
  (D : Filtered F G H) (D' : Filtered F' G' H')

/-- The original DG coefficient square for maps of three filtrations. -/
def Compatible (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') : Prop :=
  D.total.Compatible D'.total (α.app ⊤) (β.app ⊤) (γ.app ⊤)

variable {D D'}

variable [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]
  [HomologicalComplex.HasTensor (F'.obj ⊤) (G'.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F'.obj (a : EInt)) (G'.obj (b : EInt))]
  {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}

/-- The degreewise coefficient square gives the literal total cochain square. -/
theorem Compatible.totalMap (hD : D.Compatible D' α β γ) :
    HomologicalComplex.tensorHom (α.app ⊤) (β.app ⊤) ≫ D'.toTensorMap =
      D.toTensorMap ≫ γ.app ⊤ :=
  Degreewise.Compatible.tensorMap hD

/-- The constructed finite lifts commute with all three filtered coefficient maps. -/
@[reassoc]
theorem Compatible.finitePair (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f)) (a b : ℤ) :
    HomologicalComplex.tensorHom (α.app (a : EInt)) (β.app (b : EInt)) ≫
        D'.finitePair hH' a b =
      D.finitePair hH a b ≫ γ.app ((a + b : ℤ) : EInt) := by
  let fa := homOfLE (show (a : EInt) ≤ ⊤ from le_top)
  let gb := homOfLE (show (b : EInt) ≤ ⊤ from le_top)
  let ht := homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)
  letI : Mono (H'.map ht) := hH' _
  apply (cancel_mono (H'.map ht)).1
  calc
    _ = HomologicalComplex.tensorHom (α.app (a : EInt)) (β.app (b : EInt)) ≫
        (HomologicalComplex.tensorHom (F'.map fa) (G'.map gb) ≫ D'.toTensorMap) := by
      rw [Category.assoc, D'.finitePair_inclusion]
    _ = HomologicalComplex.tensorHom (α.app (a : EInt) ≫ F'.map fa)
        (β.app (b : EInt) ≫ G'.map gb) ≫ D'.toTensorMap := by
      rw [DGCochainPairing.tensorHom_comp, Category.assoc]
    _ = HomologicalComplex.tensorHom (F.map fa ≫ α.app ⊤)
        (G.map gb ≫ β.app ⊤) ≫ D'.toTensorMap := by
      rw [← α.naturality fa, ← β.naturality gb]
    _ = HomologicalComplex.tensorHom (F.map fa) (G.map gb) ≫
        (D.toTensorMap ≫ γ.app ⊤) := by
      rw [DGCochainPairing.tensorHom_comp, Category.assoc, hD.totalMap]
    _ = D.finitePair hH a b ≫ H.map ht ≫ γ.app ⊤ := by
      rw [← Category.assoc, ← D.finitePair_inclusion, Category.assoc]
    _ = (D.finitePair hH a b ≫ γ.app ((a + b : ℤ) : EInt)) ≫ H'.map ht := by
      exact (congrArg (fun z => D.finitePair hH a b ≫ z)
        (γ.naturality ht)).trans (Category.assoc _ _ _).symm

/-- The actual cochain map on an interval quotient induced by a filtered map. -/
abbrev quotientMap {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (a b : ℤ) (hab : a ≤ b) :
    intervalComplex J a b hab ⟶ intervalComplex J' a b hab :=
  (intervalQuotientNatTrans η).app
    (mk₁ (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))

/-- Interval projection naturality is an equation of the original quotient cochain maps. -/
@[reassoc]
theorem quotientMap_projection {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (a b : ℤ) (hab : a ≤ b) :
    intervalComplexπ J a b hab ≫ quotientMap η a b hab =
      η.app (b : EInt) ≫ intervalComplexπ J' a b hab :=
  intervalQuotientNatTrans_π η _

/-- Raw quotient products commute with the three coefficient maps before cycle descent. -/
@[reassoc]
theorem Compatible.rawIntervalMultiply (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t) :
    HomologicalComplex.tensorHom (α.app (b : EInt)) (β.app (d : EInt)) ≫
        rawIntervalMultiply F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          b d s t hst hupper =
      rawIntervalMultiply F G H hH D.toTensorMap D.preservesFiltration
        b d s t hst hupper ≫ quotientMap γ s t hst := by
  let u := homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt) by simpa using hupper)
  have hf := hD.finitePair hH hH' b d
  have hn := γ.naturality u
  have hq := quotientMap_projection γ s t hst
  calc
    _ = (HomologicalComplex.tensorHom (α.app (b : EInt)) (β.app (d : EInt)) ≫
        D'.finitePair hH' b d) ≫ H'.map u ≫ intervalComplexπ H' s t hst := by
      simp only [rawIntervalMultiply, finitePair, Category.assoc]
    _ = D.finitePair hH b d ≫ γ.app ((b + d : ℤ) : EInt) ≫
        H'.map u ≫ intervalComplexπ H' s t hst := by
      rw [hf, Category.assoc]
    _ = D.finitePair hH b d ≫ H.map u ≫
        γ.app (t : EInt) ≫ intervalComplexπ H' s t hst := by
      rw [← hn]
    _ = rawIntervalMultiply F G H hH D.toTensorMap D.preservesFiltration
        b d s t hst hupper ≫ quotientMap γ s t hst := by
      rw [← hq]
      simp only [rawIntervalMultiply, finitePair, Category.assoc]

/-- Component formula for the earned raw quotient-product square. -/
@[reassoc]
theorem Compatible.rawIntervalComponent (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((α.app (b : EInt)).f n ⊗ₘ (β.app (d : EInt)).f m) ≫
        rawIntervalComponent F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          b d s t hst hupper n m k hnm =
      rawIntervalComponent F G H hH D.toTensorMap D.preservesFiltration
        b d s t hst hupper n m k hnm ≫ (quotientMap γ s t hst).f k := by
  have hc := HomologicalComplex.congr_hom
    (hD.rawIntervalMultiply hH hH' b d s t hst hupper) k
  have hs := congrArg (fun z => HomologicalComplex.ιTensorObj
    (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫ z) hc
  simpa only [HomologicalComplex.comp_f, ι_tensorHom_f_assoc,
    rawIntervalComponent, Category.assoc] using hs

section Descent

variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

private instance tensorLeft_preservesEpimorphisms (A : C) :
    (tensorLeft A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft A)

private instance tensorRight_preservesEpimorphisms (A : C) :
    (tensorRight A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight A)

/-- The quotient-component square is earned by its epic representative projections. -/
@[reassoc]
theorem Compatible.intervalComponentProduct (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((quotientMap α a b hab).f n ⊗ₘ (quotientMap β c d hcd).f m) ≫
        intervalComponentProduct F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          a b c d s t hab hcd hst hleft hright hupper n m k hnm =
      intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm ≫
          (quotientMap γ s t hst).f k := by
  letI := intervalComponent_π_tensor_epi F G a b c d hab hcd n m
  apply (cancel_epi ((intervalComplexπ F a b hab).f n ⊗ₘ
    (intervalComplexπ G c d hcd).f m)).1
  have ha := HomologicalComplex.congr_hom (quotientMap_projection α a b hab) n
  have hb := HomologicalComplex.congr_hom (quotientMap_projection β c d hcd) m
  simp only [HomologicalComplex.comp_f] at ha hb
  calc
    _ = ((α.app (b : EInt)).f n ⊗ₘ (β.app (d : EInt)).f m) ≫
        ((intervalComplexπ F' a b hab).f n ⊗ₘ (intervalComplexπ G' c d hcd).f m) ≫
          intervalComponentProduct F' G' H' hH' D'.toTensorMap D'.preservesFiltration
            a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
      rw [tensorHom_comp_tensorHom_assoc, ha, hb, ← tensorHom_comp_tensorHom_assoc]
    _ = ((α.app (b : EInt)).f n ⊗ₘ (β.app (d : EInt)).f m) ≫
        rawIntervalComponent F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          b d s t hst hupper n m k hnm := by
      rw [intervalComponentProduct_π]
    _ = rawIntervalComponent F G H hH D.toTensorMap D.preservesFiltration
        b d s t hst hupper n m k hnm ≫ (quotientMap γ s t hst).f k :=
      hD.rawIntervalComponent hH hH' b d s t hst hupper n m k hnm
    _ = _ := by
      rw [← Category.assoc, intervalComponentProduct_π]

/-- Cycle-product compatibility follows by the actual monic output cycle inclusion. -/
@[reassoc]
theorem Compatible.intervalCyclesProduct (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.cyclesMap (quotientMap α a b hab) n ⊗ₘ
      HomologicalComplex.cyclesMap (quotientMap β c d hcd) m) ≫
        intervalCyclesProduct F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          a b c d s t hab hcd hst hleft hright hupper n m k hnm =
      intervalCyclesProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm ≫
          HomologicalComplex.cyclesMap (quotientMap γ s t hst) k := by
  apply (cancel_mono ((intervalComplex H' s t hst).iCycles k)).1
  rw [Category.assoc, intervalCyclesProduct_i,
    tensorHom_comp_tensorHom_assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.cyclesMap_i, ← tensorHom_comp_tensorHom_assoc]
  rw [hD.intervalComponentProduct hH hH' a b c d s t hab hcd hst
    hleft hright hupper n m k hnm]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    intervalCyclesProduct_i_assoc]

/-- Homology-product compatibility follows by the actual epic homology projections. -/
@[reassoc]
theorem Compatible.intervalHomologyProduct (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.homologyMap (quotientMap α a b hab) n ⊗ₘ
      HomologicalComplex.homologyMap (quotientMap β c d hcd) m) ≫
        intervalHomologyProduct F' G' H' hH' D'.toTensorMap D'.preservesFiltration
          a b c d s t hab hcd hst hleft hright hupper n m k hnm =
      intervalHomologyProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm ≫
          HomologicalComplex.homologyMap (quotientMap γ s t hst) k := by
  letI : Epi ((intervalComplex F a b hab).homologyπ n ⊗ₘ
      (intervalComplex G c d hcd).homologyπ m) :=
    epi_tensorHom_of_preservesEpimorphisms
  apply (cancel_epi ((intervalComplex F a b hab).homologyπ n ⊗ₘ
    (intervalComplex G c d hcd).homologyπ m)).1
  rw [tensorHom_comp_tensorHom_assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality, ← tensorHom_comp_tensorHom_assoc,
    intervalHomologyProduct_π]
  rw [← Category.assoc, hD.intervalCyclesProduct hH hH' a b c d s t hab hcd hst
    hleft hright hupper n m k hnm, Category.assoc]
  simp only [← HomologicalComplex.homologyπ_naturality, Category.assoc,
    intervalHomologyProduct_π_assoc]

/-- The interval compatibility required for page descent is a conclusion of the DG square. -/
theorem Compatible.intervalPairing (hD : D.Compatible D' α β γ)
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hF' : ∀ {i j : EInt} (f : i ⟶ j), Mono (F'.map f))
    (hG' : ∀ {i j : EInt} (f : i ⟶ j), Mono (G'.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f)) :
    (D.intervalPairing hF hG hH).IsCompatible (D'.intervalPairing hF' hG' hH')
      (ofMonicComplexDiagramMap hF hF' α) (ofMonicComplexDiagramMap hG hG' β)
      (ofMonicComplexDiagramMap hH hH' γ) := by
  intro n m k a b c d s t hnm hab hcd hst hleft hright hupper
  simp only [Hom.intervalComponent, intervalPairing_pair,
    ofMonicComplexDiagramMap_hom_app]
  exact hD.intervalHomologyProduct hH hH' a b c d s t hab hcd hst
    hleft hright hupper n m k hnm

/-- Every native page product commutes with the three coefficient-map components. -/
theorem Compatible.pagePair (hD : D.Compatible D' α β γ)
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hF' : ∀ {i j : EInt} (f : i ⟶ j), Mono (F'.map f))
    (hG' : ∀ {i j : EInt} (f : i ⟶ j), Mono (G'.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ) :
    (((ofMonicComplexDiagramMap hF hF' α).spectralSequencePageMap
        skeletalPageCore r hr).f pq ⊗ₘ
      ((ofMonicComplexDiagramMap hG hG' β).spectralSequencePageMap
        skeletalPageCore r hr).f pq') ≫
        (D'.intervalPairing hF' hG' hH').pagePair r hr pq pq' =
      (D.intervalPairing hF hG hH).pagePair r hr pq pq' ≫
        ((ofMonicComplexDiagramMap hH hH' γ).spectralSequencePageMap
          skeletalPageCore r hr).f (pq + pq') :=
  (hD.intervalPairing hF hG hH hF' hG' hH').pagePair r hr pq pq'

end Descent
end HomologicalComplex.DGCochainPairing.Filtered
