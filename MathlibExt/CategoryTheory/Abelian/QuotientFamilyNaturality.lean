/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap

/-!
# Naturality of quotient-family comparisons

The image-family preservation maps are earned from an actual commuting ambient
square. The quotient comparison square then follows from its actual projection
law. It is not a premise of the construction.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
variable {X Y X' Y' : C}

variable {ι : Sort w} {κ : Sort t}
variable (q : X ⟶ Y) (q' : X' ⟶ Y') [Epi q] [Epi q']
variable (a : X ⟶ X') (b : Y ⟶ Y') (h : q ≫ b = a ≫ q')
variable (Zs : ι → Subobject X) (Bs : κ → Subobject X)
  (Zt : ι → Subobject X') (Bt : κ → Subobject X')
variable (hZs : ∀ i, kernelSubobject q ≤ Zs i) (hZt : ∀ i, kernelSubobject q' ≤ Zt i)
variable (hBs : ∀ j i, Bs j ≤ Zs i) (hBt : ∀ j i, Bt j ≤ Zt i)
variable (hKs : kernelSubobject q ≤ ⨆ j, Bs j) (hKt : kernelSubobject q' ≤ ⨆ j, Bt j)
variable (haZ : ∀ i, («exists» a).obj (Zs i) ≤ Zt i)
  (haB : ∀ j, («exists» a).obj (Bs j) ≤ Bt j)

/-- The image-cycle map is constructed from the commuting square and family preservation. -/
def quotientImageCycleMap :
    ((⨅ i, («exists» q).obj (Zs i) : Subobject Y) : C) ⟶
      ((⨅ i, («exists» q').obj (Zt i) : Subobject Y') : C) :=
  infMap b _ _ (fun i => image_square_preserves q q' a b h (Zs i) (Zt i) (haZ i))

/-- The image-boundary sum map does not require kernel containment in each individual boundary. -/
def quotientImageBoundaryMap :
    ((⨆ j, («exists» q).obj (Bs j) : Subobject Y) : C) ⟶
      ((⨆ j, («exists» q').obj (Bt j) : Subobject Y') : C) :=
  supMap b _ _ (fun j => image_square_preserves q q' a b h (Bs j) (Bt j) (haB j))

lemma quotientCycle_restriction_square :
    infMap a Zs Zt haZ ≫ familyCycleRestriction q' Zt hZt =
      familyCycleRestriction q Zs hZs ≫ quotientImageCycleMap q q' a b h Zs Zt haZ := by
  apply (cancel_mono (⨅ i, («exists» q').obj (Zt i)).arrow).1
  rw [Category.assoc, familyCycleRestriction_arrow, ← Category.assoc, infMap_arrow]
  rw [Category.assoc]
  change (⨅ i, Zs i).arrow ≫ a ≫ q' =
    familyCycleRestriction q Zs hZs ≫
      (infMap b _ _ (fun i => image_square_preserves q q' a b h (Zs i) (Zt i) (haZ i)) ≫
        (⨅ i, («exists» q').obj (Zt i)).arrow)
  rw [infMap_arrow, ← Category.assoc, familyCycleRestriction_arrow, Category.assoc, h]

lemma quotientBoundary_restriction_square :
    supMap a Bs Bt haB ≫ familyBoundaryRestriction q' Bt =
      familyBoundaryRestriction q Bs ≫ quotientImageBoundaryMap q q' a b h Bs Bt haB := by
  apply (cancel_mono (⨆ j, («exists» q').obj (Bt j)).arrow).1
  rw [Category.assoc, familyBoundaryRestriction_arrow, ← Category.assoc, supMap_arrow]
  rw [Category.assoc]
  change (⨆ j, Bs j).arrow ≫ a ≫ q' =
    familyBoundaryRestriction q Bs ≫
      (supMap b _ _ (fun j => image_square_preserves q q' a b h (Bs j) (Bt j) (haB j)) ≫
        (⨆ j, («exists» q').obj (Bt j)).arrow)
  rw [supMap_arrow, ← Category.assoc, familyBoundaryRestriction_arrow, Category.assoc, h]

/-- The actual quotient-family naturality square is earned by the projection equations. -/
theorem familyQuotientIso_naturality :
    familyCokernelMap a Bs Zs Bt Zt hBs hBt haB haZ ≫
        (familyQuotientIso q' Zt Bt hZt hBt hKt).hom =
      (familyQuotientIso q Zs Bs hZs hBs hKs).hom ≫
        familyCokernelMap b (fun j => («exists» q).obj (Bs j))
          (fun i => («exists» q).obj (Zs i))
          (fun j => («exists» q').obj (Bt j)) (fun i => («exists» q').obj (Zt i))
          (fun j i => («exists» q).monotone (hBs j i))
          (fun j i => («exists» q').monotone (hBt j i))
          (fun j => image_square_preserves q q' a b h (Bs j) (Bt j) (haB j))
          (fun i => image_square_preserves q q' a b h (Zs i) (Zt i) (haZ i)) := by
  let bs := ofLE _ _ (familyBoundary_le_cycle Zs Bs hBs)
  let bt := ofLE _ _ (familyBoundary_le_cycle Zt Bt hBt)
  let qs := familyCycleRestriction q Zs hZs
  let qt := familyCycleRestriction q' Zt hZt
  let u := infMap a Zs Zt haZ
  let v := quotientImageCycleMap q q' a b h Zs Zt haZ
  let fs := familyCokernelMap a Bs Zs Bt Zt hBs hBt haB haZ
  let ft := familyCokernelMap b (fun j => («exists» q).obj (Bs j))
    (fun i => («exists» q).obj (Zs i))
    (fun j => («exists» q').obj (Bt j)) (fun i => («exists» q').obj (Zt i))
    (fun j i => («exists» q).monotone (hBs j i))
    (fun j i => («exists» q').monotone (hBt j i))
    (fun j => image_square_preserves q q' a b h (Bs j) (Bt j) (haB j))
    (fun i => image_square_preserves q q' a b h (Zs i) (Zt i) (haZ i))
  have hpS := familyCokernelMap_π a Bs Zs Bt Zt hBs hBt haB haZ
  have hpQ := π_comp_familyQuotientIso_hom q Zs Bs hZs hBs hKs
  have hpT := π_comp_familyQuotientIso_hom q' Zt Bt hZt hBt hKt
  have hpI := familyCokernelMap_π b (fun j => («exists» q).obj (Bs j))
    (fun i => («exists» q).obj (Zs i))
    (fun j => («exists» q').obj (Bt j)) (fun i => («exists» q').obj (Zt i))
    (fun j i => («exists» q).monotone (hBs j i))
    (fun j i => («exists» q').monotone (hBt j i))
    (fun j => image_square_preserves q q' a b h (Bs j) (Bt j) (haB j))
    (fun i => image_square_preserves q q' a b h (Zs i) (Zt i) (haZ i))
  have hc : u ≫ qt = qs ≫ v := quotientCycle_restriction_square q q' a b h Zs Zt hZs hZt haZ
  apply (cancel_epi (cokernel.π bs)).1
  calc
    cokernel.π bs ≫ (fs ≫ (familyQuotientIso q' Zt Bt hZt hBt hKt).hom) =
        u ≫ (qt ≫ cokernel.π (ofLE _ _ (familyImageBoundary_le_cycle q' Zt Bt hBt))) := by
      rw [← Category.assoc, hpS, Category.assoc, hpT]
    _ = qs ≫ (v ≫ cokernel.π (ofLE _ _ (familyImageBoundary_le_cycle q' Zt Bt hBt))) := by
      rw [← Category.assoc, hc, Category.assoc]
    _ = cokernel.π bs ≫ ((familyQuotientIso q Zs Bs hZs hBs hKs).hom ≫ ft) := by
      rw [← hpI, ← Category.assoc, ← hpQ, Category.assoc]

end CategoryTheory.Subobject
