/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.QuotientSubobject

/-!
# Maps of subobject families

An ambient map preserving each member induces actual maps on intersections and
sums. Their inclusion squares and identity/composition laws follow from the
ambient-arrow equations. No preservation of arbitrary intersections by the
ambient image functor is assumed.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C]
variable {X Y Z : C}

/-- The native image factor followed by an actual inclusion into the target subobject. -/
def between (f : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (h : («exists» f).obj U ≤ V) : (U : C) ⟶ (V : C) :=
  (imageFactorisation f U).F.e ≫ ofLE _ _ h

@[reassoc]
lemma between_arrow (f : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (h : («exists» f).obj U ≤ V) : between f U V h ≫ V.arrow = U.arrow ≫ f := by
  rw [between, Category.assoc, ofLE_arrow]
  exact (imageFactorisation f U).F.fac

lemma identity_preserves (U : Subobject X) : («exists» (𝟙 X)).obj U ≤ U := by
  simpa only [exists_iso_map, map_id] using (le_rfl : U ≤ U)

lemma composition_preserves (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Subobject X) (V : Subobject Y) (W : Subobject Z)
    (hf : («exists» f).obj U ≤ V) (hg : («exists» g).obj V ≤ W) :
    («exists» (f ≫ g)).obj U ≤ W := by
  rw [exists_comp]
  exact ((«exists» g).monotone hf).trans hg

@[simp]
lemma between_id (U : Subobject X) : between (𝟙 X) U U (identity_preserves U) = 𝟙 (U : C) := by
  apply (cancel_mono U.arrow).1
  rw [between_arrow, Category.comp_id, Category.id_comp]

lemma between_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Subobject X) (V : Subobject Y) (W : Subobject Z)
    (hf : («exists» f).obj U ≤ V) (hg : («exists» g).obj V ≤ W) :
    between (f ≫ g) U W (composition_preserves f g U V W hf hg) =
      between f U V hf ≫ between g V W hg := by
  apply (cancel_mono W.arrow).1
  rw [between_arrow, Category.assoc, between_arrow, ← Category.assoc, between_arrow,
    Category.assoc]

variable {X' Y' : C}

/-- A commuting square sends the actual source image into the actual target image. -/
lemma image_square_preserves (q : X ⟶ Y) (q' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : q ≫ b = a ≫ q')
    (U : Subobject X) (V : Subobject X') (hU : («exists» a).obj U ≤ V) :
    («exists» b).obj ((«exists» q).obj U) ≤ («exists» q').obj V := by
  rw [← exists_comp, h, exists_comp]
  exact («exists» q').monotone hU

variable {ι : Sort w} {κ : Sort t}

section Inf
variable [∀ A : C, CompleteSemilatticeInf (Subobject A)]

private lemma family_iInf_le {A : C} (U : ι → Subobject A) (i : ι) : (⨅ k, U k) ≤ U i :=
  Subobject.sInf_le (Set.range U) (U i) ⟨i, rfl⟩

private lemma family_le_iInf {A : C} (U : ι → Subobject A) (V : Subobject A)
    (h : ∀ i, V ≤ U i) : V ≤ ⨅ i, U i :=
  Subobject.le_sInf (Set.range U) V (by rintro W ⟨i, rfl⟩; exact h i)

lemma image_inf_le (f : X ⟶ Y) (U : ι → Subobject X) (V : ι → Subobject Y)
    (h : ∀ i, («exists» f).obj (U i) ≤ V i) :
    («exists» f).obj (⨅ i, U i) ≤ ⨅ i, V i :=
  family_le_iInf V _ (fun i => ((«exists» f).monotone (family_iInf_le U i)).trans (h i))

/-- The intersection map is constructed from the actual preservation inequalities. -/
def infMap (f : X ⟶ Y) (U : ι → Subobject X) (V : ι → Subobject Y)
    (h : ∀ i, («exists» f).obj (U i) ≤ V i) :
    ((⨅ i, U i : Subobject X) : C) ⟶ ((⨅ i, V i : Subobject Y) : C) :=
  between f _ _ (image_inf_le f U V h)

@[reassoc]
lemma infMap_arrow (f : X ⟶ Y) (U : ι → Subobject X) (V : ι → Subobject Y)
    (h : ∀ i, («exists» f).obj (U i) ≤ V i) :
    infMap f U V h ≫ (⨅ i, V i).arrow = (⨅ i, U i).arrow ≫ f :=
  between_arrow _ _ _ _

@[simp]
lemma infMap_id (U : ι → Subobject X) :
    infMap (𝟙 X) U U (fun i => identity_preserves (U i)) = 𝟙 _ := by
  apply (cancel_mono (⨅ i, U i).arrow).1
  rw [infMap_arrow, Category.comp_id, Category.id_comp]

lemma infMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : ι → Subobject X) (V : ι → Subobject Y) (W : ι → Subobject Z)
    (hf : ∀ i, («exists» f).obj (U i) ≤ V i)
    (hg : ∀ i, («exists» g).obj (V i) ≤ W i) :
    infMap (f ≫ g) U W (fun i => composition_preserves f g (U i) (V i) (W i) (hf i) (hg i)) =
      infMap f U V hf ≫ infMap g V W hg := by
  apply (cancel_mono (⨅ i, W i).arrow).1
  rw [infMap_arrow, Category.assoc, infMap_arrow, ← Category.assoc, infMap_arrow,
    Category.assoc]

end Inf

section Sup
variable [∀ A : C, CompleteSemilatticeSup (Subobject A)]

private lemma family_le_iSup {A : C} (U : κ → Subobject A) (j : κ) : U j ≤ ⨆ k, U k :=
  Subobject.le_sSup (Set.range U) (U j) ⟨j, rfl⟩

private lemma family_iSup_le {A : C} (U : κ → Subobject A) (V : Subobject A)
    (h : ∀ j, U j ≤ V) : (⨆ j, U j) ≤ V :=
  Subobject.sSup_le (Set.range U) V (by rintro W ⟨j, rfl⟩; exact h j)

lemma image_sup_le (f : X ⟶ Y) (U : κ → Subobject X) (V : κ → Subobject Y)
    (h : ∀ j, («exists» f).obj (U j) ≤ V j) :
    («exists» f).obj (⨆ j, U j) ≤ ⨆ j, V j := by
  apply ((existsPullbackAdj f).gc _ _).2
  apply family_iSup_le U
  intro j
  exact ((existsPullbackAdj f).gc _ _).1 ((h j).trans (family_le_iSup V j))

/-- The sum map uses the native image-left-adjoint supremum law. -/
def supMap (f : X ⟶ Y) (U : κ → Subobject X) (V : κ → Subobject Y)
    (h : ∀ j, («exists» f).obj (U j) ≤ V j) :
    ((⨆ j, U j : Subobject X) : C) ⟶ ((⨆ j, V j : Subobject Y) : C) :=
  between f _ _ (image_sup_le f U V h)

@[reassoc]
lemma supMap_arrow (f : X ⟶ Y) (U : κ → Subobject X) (V : κ → Subobject Y)
    (h : ∀ j, («exists» f).obj (U j) ≤ V j) :
    supMap f U V h ≫ (⨆ j, V j).arrow = (⨆ j, U j).arrow ≫ f :=
  between_arrow _ _ _ _

@[simp]
lemma supMap_id (U : κ → Subobject X) :
    supMap (𝟙 X) U U (fun j => identity_preserves (U j)) = 𝟙 _ := by
  apply (cancel_mono (⨆ j, U j).arrow).1
  rw [supMap_arrow, Category.comp_id, Category.id_comp]

lemma supMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : κ → Subobject X) (V : κ → Subobject Y) (W : κ → Subobject Z)
    (hf : ∀ j, («exists» f).obj (U j) ≤ V j)
    (hg : ∀ j, («exists» g).obj (V j) ≤ W j) :
    supMap (f ≫ g) U W (fun j => composition_preserves f g (U j) (V j) (W j) (hf j) (hg j)) =
      supMap f U V hf ≫ supMap g V W hg := by
  apply (cancel_mono (⨆ j, W j).arrow).1
  rw [supMap_arrow, Category.assoc, supMap_arrow, ← Category.assoc, supMap_arrow,
    Category.assoc]

end Sup

section Quotient
variable [∀ A : C, CompleteSemilatticeInf (Subobject A)]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)] [HasCokernels C]

lemma sum_le_intersection (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (h : ∀ j i, Bs j ≤ Zs i) : (⨆ j, Bs j) ≤ ⨅ i, Zs i :=
  family_iSup_le Bs _ (fun j => family_le_iInf Zs _ (h j))

lemma familyInclusion_square (f : X ⟶ Y)
    (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j)
    (hZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i) :
    supMap f Bs Bt hB ≫ ofLE _ _ (sum_le_intersection Bt Zt ht) =
      ofLE _ _ (sum_le_intersection Bs Zs hs) ≫ infMap f Zs Zt hZ := by
  apply (cancel_mono (⨅ i, Zt i).arrow).1
  rw [Category.assoc, ofLE_arrow, supMap_arrow,
    Category.assoc, infMap_arrow, ← Category.assoc, ofLE_arrow]

/-- The actual induced map of the family cokernels is a native cokernel-functor map. -/
def familyCokernelArrow (f : X ⟶ Y)
    (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j)
    (hZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i) :
    Arrow.mk (ofLE _ _ (sum_le_intersection Bs Zs hs)) ⟶
      Arrow.mk (ofLE _ _ (sum_le_intersection Bt Zt ht)) where
  left := supMap f Bs Bt hB
  right := infMap f Zs Zt hZ
  w := familyInclusion_square f Bs Zs Bt Zt hs ht hB hZ

def familyCokernelMap (f : X ⟶ Y)
    (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j)
    (hZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i) :=
  (coker (C := C)).map (familyCokernelArrow f Bs Zs Bt Zt hs ht hB hZ)

@[reassoc]
lemma familyCokernelMap_π (f : X ⟶ Y)
    (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j)
    (hZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i) :
    cokernel.π (ofLE _ _ (sum_le_intersection Bs Zs hs)) ≫
        familyCokernelMap f Bs Zs Bt Zt hs ht hB hZ =
      infMap f Zs Zt hZ ≫ cokernel.π (ofLE _ _ (sum_le_intersection Bt Zt ht)) :=
  cokernel.π_desc _ _ _

@[simp]
lemma familyCokernelArrow_id (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (h : ∀ j i, Bs j ≤ Zs i) :
    familyCokernelArrow (𝟙 X) Bs Zs Bs Zs h h
      (fun j => identity_preserves (Bs j)) (fun i => identity_preserves (Zs i)) =
        𝟙 (Arrow.mk (ofLE _ _ (sum_le_intersection Bs Zs h))) := by
  apply Arrow.Hom.ext
  · exact supMap_id Bs
  · exact infMap_id Zs

@[simp]
lemma familyCokernelMap_id (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (h : ∀ j i, Bs j ≤ Zs i) :
    familyCokernelMap (𝟙 X) Bs Zs Bs Zs h h
      (fun j => identity_preserves (Bs j)) (fun i => identity_preserves (Zs i)) = 𝟙 _ := by
  rw [familyCokernelMap, familyCokernelArrow_id]
  exact Functor.map_id _ _

lemma familyCokernelArrow_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (B₀ : κ → Subobject X) (Z₀ : ι → Subobject X)
    (B₁ : κ → Subobject Y) (Z₁ : ι → Subobject Y)
    (B₂ : κ → Subobject Z) (Z₂ : ι → Subobject Z)
    (h₀ : ∀ j i, B₀ j ≤ Z₀ i) (h₁ : ∀ j i, B₁ j ≤ Z₁ i) (h₂ : ∀ j i, B₂ j ≤ Z₂ i)
    (hfB : ∀ j, («exists» f).obj (B₀ j) ≤ B₁ j)
    (hfZ : ∀ i, («exists» f).obj (Z₀ i) ≤ Z₁ i)
    (hgB : ∀ j, («exists» g).obj (B₁ j) ≤ B₂ j)
    (hgZ : ∀ i, («exists» g).obj (Z₁ i) ≤ Z₂ i) :
    familyCokernelArrow (f ≫ g) B₀ Z₀ B₂ Z₂ h₀ h₂
      (fun j => composition_preserves f g (B₀ j) (B₁ j) (B₂ j) (hfB j) (hgB j))
      (fun i => composition_preserves f g (Z₀ i) (Z₁ i) (Z₂ i) (hfZ i) (hgZ i)) =
    familyCokernelArrow f B₀ Z₀ B₁ Z₁ h₀ h₁ hfB hfZ ≫
      familyCokernelArrow g B₁ Z₁ B₂ Z₂ h₁ h₂ hgB hgZ := by
  apply Arrow.Hom.ext
  · exact supMap_comp f g B₀ B₁ B₂ hfB hgB
  · exact infMap_comp f g Z₀ Z₁ Z₂ hfZ hgZ

/-- Composition is the actual native cokernel functor law, with the constructed family maps. -/
lemma familyCokernelMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (B₀ : κ → Subobject X) (Z₀ : ι → Subobject X)
    (B₁ : κ → Subobject Y) (Z₁ : ι → Subobject Y)
    (B₂ : κ → Subobject Z) (Z₂ : ι → Subobject Z)
    (h₀ : ∀ j i, B₀ j ≤ Z₀ i) (h₁ : ∀ j i, B₁ j ≤ Z₁ i) (h₂ : ∀ j i, B₂ j ≤ Z₂ i)
    (hfB : ∀ j, («exists» f).obj (B₀ j) ≤ B₁ j)
    (hfZ : ∀ i, («exists» f).obj (Z₀ i) ≤ Z₁ i)
    (hgB : ∀ j, («exists» g).obj (B₁ j) ≤ B₂ j)
    (hgZ : ∀ i, («exists» g).obj (Z₁ i) ≤ Z₂ i) :
    familyCokernelMap (f ≫ g) B₀ Z₀ B₂ Z₂ h₀ h₂
      (fun j => composition_preserves f g (B₀ j) (B₁ j) (B₂ j) (hfB j) (hgB j))
      (fun i => composition_preserves f g (Z₀ i) (Z₁ i) (Z₂ i) (hfZ i) (hgZ i)) =
    familyCokernelMap f B₀ Z₀ B₁ Z₁ h₀ h₁ hfB hfZ ≫
      familyCokernelMap g B₁ Z₁ B₂ Z₂ h₁ h₂ hgB hgZ := by
  rw [familyCokernelMap, familyCokernelArrow_comp]
  exact Functor.map_comp _ _ _

end Quotient

end CategoryTheory.Subobject
