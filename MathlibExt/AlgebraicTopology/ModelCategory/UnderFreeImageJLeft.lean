/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageJFactorization

/-!
# Forgetting the literal free-image attaching histories

Do not forget a discrete coproduct as a coproduct on carriers. Compare each actual relative
cofan with the free image of a base cofan, read both injection legs, and remove the common
`D` summand by a binary-coproduct pushout. Connected strict-limit and whole cocones forget
on the same ordinal. The chosen free J first leg therefore has an original J-cell carrier.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex
open HomotopicalAlgebra.CellularLocalizationSmallness

namespace HomotopicalAlgebra.UnderFreeImageEligibility

section Cofans

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] (D : C)

/-- The naturality square on the free summand is a pushout, without forgetting a discrete cofan. -/
theorem freeSummand_pushout {A B : C} (m : A ⟶ B) :
    IsPushout coprod.inr m ((Under.costar D).map m).right coprod.inr := by
  change IsPushout (coprod.inr : A ⟶ D ⨿ A) m (coprod.map (𝟙 D) m) coprod.inr
  apply IsPushout.mk' (by simp)
  · intro W x y hx hy
    apply coprod.hom_ext
    · simpa only [← Category.assoc, coprod.inl_map, Category.id_comp] using
        congrArg (fun k => (coprod.inl : D ⟶ D ⨿ A) ≫ k) hx
    · exact hy
  · intro W a b h
    refine ⟨coprod.desc (coprod.inl ≫ a) b, ?_, by simp⟩
    apply coprod.hom_ext
    · simp
    · simpa [Category.assoc] using h.symm

variable [HasCoproducts.{w} C] {E : Type w}

/-- Compare the exact relative cofan with the free image of the chosen base cofan. -/
def freeCofanIso (A : E → C) (s : Cofan (fun e => (Under.costar D).obj (A e)))
    (hs : IsColimit s) : (Under.costar D).obj (∐ A) ≅ s.pt :=
  let hc := UnderFreeImageAttachCells.freeCofanIsColimit D _ (coproductIsCoproduct A)
  hc.coconePointUniqueUpToIso hs

/-- This comparison carries the actual free injection to the original relative injection. -/
theorem freeCofanIso_inj (A : E → C) (s : Cofan (fun e => (Under.costar D).obj (A e)))
    (hs : IsColimit s) (e : E) :
    (Under.costar D).map (Sigma.ι A e) ≫ (freeCofanIso D A s hs).hom = s.inj e :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (UnderFreeImageAttachCells.freeCofanIsColimit D _ (coproductIsCoproduct A)) hs ⟨e⟩

end Cofans

section Attach

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] {D : C}
  {P : MorphismProperty C} {X Y : Under D} {f : X ⟶ Y}

/-- Each actual relative label is literally the free image of a base label. -/
def originalLabel (r : (freeFamily D P).toSet) : P.toSet :=
  ((ofHoms_iff _ r.1.hom).mp r.2).choose

/-- The choice uses equality of the actual arrows, not an isomorphism closure of the family. -/
theorem originalLabel_eq (r : (freeFamily D P).toSet) :
    Arrow.mk r.1.hom = Arrow.mk ((Under.costar D).map (originalLabel r).1.hom) :=
  ((ofHoms_iff _ r.1.hom).mp r.2).choose_spec

/-- Retype both cofans by the literal original labels, leaving the attaching square's points. -/
def readFreeAttachment (c : AttachCells.{w} (freeFamily D P).homFamily f) :
    AttachCells.{w} (fun a : P.toSet => (Under.costar D).map a.1.hom) f :=
  c.reindexCellTypes (fun a : P.toSet => (Under.costar D).map a.1.hom)
    originalLabel (fun r => eqToIso (originalLabel_eq r))

section Mapped

variable [HasCoproducts.{w} C]
  (c : AttachCells.{w} (fun a : P.toSet => (Under.costar D).map a.1.hom) f)

/-- The base source coproduct compares to the actual source cofan. -/
abbrev sourceCofanIso :
    (Under.costar D).obj (∐ fun e : c.ι => (c.π e).1.left) ≅ c.cofan₁.pt :=
  freeCofanIso D _ c.cofan₁ c.isColimit₁

/-- The base target coproduct compares to the actual target cofan. -/
abbrev targetCofanIso :
    (Under.costar D).obj (∐ fun e : c.ι => (c.π e).1.right) ≅ c.cofan₂.pt :=
  freeCofanIso D _ c.cofan₂ c.isColimit₂

/-- The base coproduct arrow uses the original labels, not the carriers of the free coproduct. -/
abbrev baseCoproductMap : (∐ fun e : c.ι => (c.π e).1.left) ⟶
    (∐ fun e : c.ι => (c.π e).1.right) :=
  Sigma.desc (fun e => (c.π e).1.hom ≫ Sigma.ι (fun k => (c.π k).1.right) e)

/-- The readbacks at both injections identify the actual relative coproduct arrow. -/
theorem cofanMap_readback : (sourceCofanIso c).hom ≫ c.m =
    (Under.costar D).map (baseCoproductMap c) ≫ (targetCofanIso c).hom := by
  let A (e : c.ι) := (c.π e).1.left
  let B (e : c.ι) := (c.π e).1.right
  apply Cofan.IsColimit.hom_ext
    (UnderFreeImageAttachCells.freeCofanIsColimit D _ (coproductIsCoproduct A))
  intro e
  change (Under.costar D).map (Sigma.ι A e) ≫ (sourceCofanIso c).hom ≫ c.m =
    (Under.costar D).map (Sigma.ι A e) ≫
      (Under.costar D).map (baseCoproductMap c) ≫ (targetCofanIso c).hom
  rw [← Category.assoc, freeCofanIso_inj, c.hm, ← Category.assoc, ← Functor.map_comp,
    Sigma.ι_comp_desc, Functor.map_comp, Category.assoc, freeCofanIso_inj]

/-- The forgotten attachment's top map is the actual source-cofan mate. -/
abbrev baseG₁ : (∐ fun e : c.ι => (c.π e).1.left) ⟶ X.right :=
  coprod.inr ≫ ((sourceCofanIso c).hom ≫ c.g₁).right

/-- The forgotten attachment's bottom map is the actual target-cofan mate. -/
abbrev baseG₂ : (∐ fun e : c.ι => (c.π e).1.right) ⟶ Y.right :=
  coprod.inr ≫ ((targetCofanIso c).hom ≫ c.g₂).right

/-- The exact relative pushout gives the base square after removing the common D summand. -/
theorem baseAttachment_pushout : IsPushout (baseG₁ c) (baseCoproductMap c) f.right (baseG₂ c) := by
  let a := (sourceCofanIso c).hom ≫ c.g₁
  let b := (targetCofanIso c).hom ≫ c.g₂
  let m := baseCoproductMap c
  have h : IsPushout a ((Under.costar D).map m) f b :=
    c.isPushout.of_iso' (sourceCofanIso c) (Iso.refl _) (targetCofanIso c) (Iso.refl _)
      (by simp [a]) (cofanMap_readback c) (by simp) (by simp [b])
  have hu : IsPushout a.right ((Under.costar D).map m).right f.right b.right :=
    h.map (Under.forget D)
  exact (freeSummand_pushout D m).paste_horiz hu

/-- Recover the original-label attachment at the actual carrier endpoints and incidence type. -/
def baseAttachmentOfFree : AttachCells.{w} P.homFamily f.right where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk _ (Sigma.ι _)
  cofan₂ := Cofan.mk _ (Sigma.ι _)
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := baseCoproductMap c
  hm _ := Sigma.ι_comp_desc _ _
  g₁ := baseG₁ c
  g₂ := baseG₂ c
  isPushout := baseAttachment_pushout c

end Mapped

/-- Forget one exact relative image attachment using the two original relative cofans. -/
def forgetAttachment [HasCoproducts.{w} C]
    (c : AttachCells.{w} (freeFamily D P).homFamily f) : AttachCells.{w} P.homFamily f.right :=
  baseAttachmentOfFree (readFreeAttachment c)

/-- The occurrence type at a forgotten successor is the supplied occurrence type. -/
theorem forgetAttachment_occurrences [HasCoproducts.{w} C]
    (c : AttachCells.{w} (freeFamily D P).homFamily f) : (forgetAttachment c).ι = c.ι := rfl

end Attach

section Histories

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] [HasCoproducts.{w} C] {D : C}
  {P : MorphismProperty C} {X Y : Under D} {f : X ⟶ Y}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  (c : RelativeCellComplex.{w} (fun _ : O => (freeFamily D P).homFamily) f)

/-- Forget the exact history on the same order, including the strict and whole colimits. -/
def forgetFreeHistory : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f.right where
  F := c.F ⋙ Under.forget D
  isoBot := (Under.forget D).mapIso c.isoBot
  isWellOrderContinuous := by
    let := c.isWellOrderContinuous
    exact forget_continuous c.F
  incl := Functor.whiskerRight c.incl (Under.forget D)
  isColimit := by
    letI : IsConnected O := IsFiltered.isConnected O
    exact isColimitOfPreserves (Under.forget D) c.isColimit
  fac := congrArg (fun m => m.right) c.fac
  attachCells j hj := forgetAttachment (c.attachCells j hj)

end Histories

section Chosen

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C] {D : C}
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)] {d : CofibrantGenerationData C κ}
  (h : CellularSource d) (hμ : commonSmallBound h < μ) {X Y : Under D} (f : X ⟶ Y)

/-- The actual μ left leg has its original J-cell carrier, at its unchanged middle endpoint. -/
def chosenJ_carrierHistory :
    RelativeCellComplex.{w} (fun _ : μ.ord.ToType => d.J.homFamily) (chosenJ h hμ f).i.right := by
  letI := d.J_smallObject.hasCoproducts
  letI := eligibleAt_freeJ (D := D) h μ hμ
  exact forgetFreeHistory (SmallObject.relativeCellComplexιObj (freeFamily D d.J) μ f)

/-- The actual carrier left leg is an original trivial cofibration by cellular closure. -/
theorem chosenJ_left_baseTrivialCofibration : trivialCofibrations C (chosenJ h hμ f).i.right := by
  let c := chosenJ_carrierHistory h hμ f
  have hcell := SmallObject.relativeCellComplex_mem_relativeCellMaps d.J c
  have hl := d.J.transfiniteCompositions_pushouts_coproducts_le_llp_rlp _ hcell
  rwa [d.J_rlp, fibrations_llp] at hl

end Chosen

end HomotopicalAlgebra.UnderFreeImageEligibility
