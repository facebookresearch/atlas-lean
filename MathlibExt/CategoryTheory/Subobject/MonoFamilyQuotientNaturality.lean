/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.MonoInfNaturality

/-!
# Natural mono charts on quotients of subobject families

The sum and nonempty intersection charts carry the actual source inclusion to
its image inclusion. The cokernel isomorphism is native cokernel.mapIso of that
square. Its naturality is earned from actual projection and mono-intersection
naturality equations.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C] [HasCokernels C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {X Y X' Y' : C} {ι : Sort w} [Nonempty ι] {κ : Sort t}

lemma map_iSup_of_mono (j : X ⟶ Y) [Mono j] (B : κ → Subobject X) :
    (map j).obj (⨆ k, B k) = ⨆ k, (map j).obj (B k) := by
  apply le_antisymm
  · apply ((mapPullbackAdj j).gc _ _).2
    apply Subobject.sSup_le (Set.range B)
    rintro U ⟨k, rfl⟩
    exact ((mapPullbackAdj j).gc _ _).1
      (Subobject.le_sSup (Set.range (fun k => (map j).obj (B k))) _ ⟨k, rfl⟩)
  · apply Subobject.sSup_le (Set.range (fun k => (map j).obj (B k)))
    rintro U ⟨k, rfl⟩
    exact (map j).monotone (Subobject.le_sSup (Set.range B) _ ⟨k, rfl⟩)

def monoFamilyBoundaryIso (j : X ⟶ Y) [Mono j] (B : κ → Subobject X) :
    ((⨆ k, B k : Subobject X) : C) ≅ ((⨆ k, (map j).obj (B k) : Subobject Y) : C) :=
  (mappedSubobjectUnderlyingIso j (⨆ k, B k)).symm ≪≫
    eqToIso (congrArg (fun U : Subobject Y => (U : C)) (map_iSup_of_mono j B))

@[reassoc]
lemma monoFamilyBoundaryIso_arrow (j : X ⟶ Y) [Mono j] (B : κ → Subobject X) :
    (monoFamilyBoundaryIso j B).hom ≫ (⨆ k, (map j).obj (B k)).arrow =
      (⨆ k, B k).arrow ≫ j := by
  rw [monoFamilyBoundaryIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have h := arrow_congr _ _ (map_iSup_of_mono j B)
  rw [h]
  exact mappedSubobjectUnderlyingIso_inv_arrow j (⨆ k, B k)

lemma monoFamilyInclusion_square (j : X ⟶ Y) [Mono j]
    (Z : ι → Subobject X) (B : κ → Subobject X) (h : ∀ k i, B k ≤ Z i) :
    ofLE _ _ (sum_le_intersection B Z h) ≫ (monoInfImageIso j Z).hom =
      (monoFamilyBoundaryIso j B).hom ≫
        ofLE _ _ (sum_le_intersection (fun k => (map j).obj (B k))
          (fun i => (map j).obj (Z i)) (fun k i => (map j).monotone (h k i))) := by
  apply (cancel_mono (⨅ i, (map j).obj (Z i)).arrow).1
  rw [Category.assoc, monoInfImageIso_hom_arrow, ← Category.assoc, ofLE_arrow]
  rw [Category.assoc, ofLE_arrow, monoFamilyBoundaryIso_arrow, Category.assoc]

/-- The family chart is the native cokernel map of the actual two family isomorphisms. -/
def monoFamilyQuotientIso (j : X ⟶ Y) [Mono j]
    (Z : ι → Subobject X) (B : κ → Subobject X) (h : ∀ k i, B k ≤ Z i) :
    cokernel (ofLE _ _ (sum_le_intersection B Z h)) ≅
      cokernel (ofLE _ _ (sum_le_intersection (fun k => (map j).obj (B k))
        (fun i => (map j).obj (Z i)) (fun k i => (map j).monotone (h k i)))) :=
  cokernel.mapIso _ _ (monoFamilyBoundaryIso j B) (monoInfImageIso j Z)
    (monoFamilyInclusion_square j Z B h)

@[reassoc]
lemma π_comp_monoFamilyQuotientIso_hom (j : X ⟶ Y) [Mono j]
    (Z : ι → Subobject X) (B : κ → Subobject X) (h : ∀ k i, B k ≤ Z i) :
    cokernel.π (ofLE _ _ (sum_le_intersection B Z h)) ≫ (monoFamilyQuotientIso j Z B h).hom =
      (monoInfImageIso j Z).hom ≫
        cokernel.π (ofLE _ _ (sum_le_intersection (fun k => (map j).obj (B k))
          (fun i => (map j).obj (Z i)) (fun k i => (map j).monotone (h k i)))) :=
  cokernel.π_desc _ _ _

variable (j : X ⟶ Y) (j' : X' ⟶ Y') [Mono j] [Mono j']
variable (a : X ⟶ X') (b : Y ⟶ Y') (hsq : j ≫ b = a ≫ j')
variable (Zs : ι → Subobject X) (Bs : κ → Subobject X)
  (Zt : ι → Subobject X') (Bt : κ → Subobject X')
variable (hs : ∀ k i, Bs k ≤ Zs i) (ht : ∀ k i, Bt k ≤ Zt i)
variable (hZ : ∀ i, («exists» a).obj (Zs i) ≤ Zt i)
  (hB : ∀ k, («exists» a).obj (Bs k) ≤ Bt k)

/-- Actual ambient and family maps induce the mono quotient-chart naturality square. -/
theorem monoFamilyQuotientIso_naturality :
    familyCokernelMap a Bs Zs Bt Zt hs ht hB hZ ≫ (monoFamilyQuotientIso j' Zt Bt ht).hom =
      (monoFamilyQuotientIso j Zs Bs hs).hom ≫
        familyCokernelMap b (fun k => (map j).obj (Bs k)) (fun i => (map j).obj (Zs i))
          (fun k => (map j').obj (Bt k)) (fun i => (map j').obj (Zt i))
          (fun k i => (map j).monotone (hs k i)) (fun k i => (map j').monotone (ht k i))
          (fun k => by simpa only [exists_iso_map j, exists_iso_map j'] using
            image_square_preserves j j' a b hsq (Bs k) (Bt k) (hB k))
          (monoImage_preserves j j' a b hsq Zs Zt hZ) := by
  let bs := ofLE _ _ (sum_le_intersection Bs Zs hs)
  let fs := familyCokernelMap a Bs Zs Bt Zt hs ht hB hZ
  let ft := familyCokernelMap b (fun k => (map j).obj (Bs k)) (fun i => (map j).obj (Zs i))
    (fun k => (map j').obj (Bt k)) (fun i => (map j').obj (Zt i))
    (fun k i => (map j).monotone (hs k i)) (fun k i => (map j').monotone (ht k i))
    (fun k => by simpa only [exists_iso_map j, exists_iso_map j'] using
      image_square_preserves j j' a b hsq (Bs k) (Bt k) (hB k))
    (monoImage_preserves j j' a b hsq Zs Zt hZ)
  have hpS := familyCokernelMap_π a Bs Zs Bt Zt hs ht hB hZ
  have hpQ := π_comp_monoFamilyQuotientIso_hom j Zs Bs hs
  have hpT := π_comp_monoFamilyQuotientIso_hom j' Zt Bt ht
  have hpI := familyCokernelMap_π b (fun k => (map j).obj (Bs k)) (fun i => (map j).obj (Zs i))
    (fun k => (map j').obj (Bt k)) (fun i => (map j').obj (Zt i))
    (fun k i => (map j).monotone (hs k i)) (fun k i => (map j').monotone (ht k i))
    (fun k => by simpa only [exists_iso_map j, exists_iso_map j'] using
      image_square_preserves j j' a b hsq (Bs k) (Bt k) (hB k))
    (monoImage_preserves j j' a b hsq Zs Zt hZ)
  have hc := monoInfImageIso_naturality j j' a b hsq Zs Zt hZ
  apply (cancel_epi (cokernel.π bs)).1
  calc
    cokernel.π bs ≫ (fs ≫ (monoFamilyQuotientIso j' Zt Bt ht).hom) =
        infMap a Zs Zt hZ ≫ ((monoInfImageIso j' Zt).hom ≫
          cokernel.π (ofLE _ _ (sum_le_intersection (fun k => (map j').obj (Bt k))
            (fun i => (map j').obj (Zt i)) (fun k i => (map j').monotone (ht k i))))) := by
      rw [← Category.assoc, hpS, Category.assoc, hpT]
    _ = (monoInfImageIso j Zs).hom ≫
        (monoImageInfMap j j' a b hsq Zs Zt hZ ≫
          cokernel.π (ofLE _ _ (sum_le_intersection (fun k => (map j').obj (Bt k))
            (fun i => (map j').obj (Zt i)) (fun k i => (map j').monotone (ht k i))))) := by
      rw [← Category.assoc, hc, Category.assoc]
    _ = cokernel.π bs ≫ ((monoFamilyQuotientIso j Zs Bs hs).hom ≫ ft) := by
      rw [← hpI, ← Category.assoc, ← hpQ, Category.assoc]

end CategoryTheory.Subobject
