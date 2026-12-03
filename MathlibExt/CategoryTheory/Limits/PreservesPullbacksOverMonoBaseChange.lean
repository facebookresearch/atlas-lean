/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
-- Ported to ATLAS; imports and explicit mapped-cone proofs adapted for Lean/Mathlib 4.36.
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Limits/PreservesPullbacksOverMonoBaseChange.lean`
(Apache License 2.0).
-/
/-
The mapped-cone universal-property argument is adapted from
`Mathlib/CategoryTheory/Limits/Shapes/Pullback/Mono.lean` (Mathlib):
Copyright (c) 2018 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Andrew Yang
-/

module

public import MathlibExt.CategoryTheory.Comma.Over.OverPostFiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

@[expose] public section

/-!
# Fixed-base pullback preservation along monomorphisms

Pullback preservation over an object descends to any monic subobject. The source needs only the
pullbacks over the smaller base. No monicity or pullback hypothesis in the target is required.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Pullback preservation descends from a pair of arrows after postcomposing both arrows with a
monomorphism. The image of the monomorphism need not be monic. -/
theorem preservesPullback_of_mono_baseChange
    (F : C ⥤ D) {X Y : C} (i : X ⟶ Y) [Mono i]
    {A B : C} (f : A ⟶ X) (g : B ⟶ X) [HasPullback f g]
    [hpres : PreservesLimit (cospan (f ≫ i) (g ≫ i)) F] :
    PreservesLimit (cospan f g) F := by
  let s : PullbackCone f g :=
    PullbackCone.mk (pullback.fst f g) (pullback.snd f g) pullback.condition
  have hs : IsLimit s := pullbackIsPullback f g
  apply preservesLimit_of_preserves_limit_cone hs
  refine (s.isLimitMapConeEquiv F).symm ?_
  let t : PullbackCone (f ≫ i) (g ≫ i) :=
    PullbackCone.mk s.fst s.snd
      ((Category.assoc s.fst f i).symm.trans
        ((congrArg (fun k => k ≫ i) s.condition).trans
          (Category.assoc s.snd g i)))
  have ht : IsLimit t := PullbackCone.isLimitOfCompMono f g i s hs
  have hFt : IsLimit (t.map F) :=
    isLimitPullbackConeMapOfIsLimit F _ ht
  have hf : F.map f ≫ F.map i = F.map (f ≫ i) := (F.map_comp f i).symm
  have hg : F.map g ≫ F.map i = F.map (g ≫ i) := (F.map_comp g i).symm
  have hcomm : F.map s.fst ≫ F.map f = F.map s.snd ≫ F.map g := by
    rw [← F.map_comp, ← F.map_comp, s.condition]
  let mapped : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map s.fst) (F.map s.snd) hcomm
  have hMapped : IsLimit mapped := by
    apply PullbackCone.isLimitAux'
    intro r
    let rt : PullbackCone (F.map (f ≫ i)) (F.map (g ≫ i)) :=
      PullbackCone.mk r.fst r.snd (by
        rw [← hf, ← hg, ← Category.assoc, ← Category.assoc, r.condition])
    refine ⟨hFt.lift rt, hFt.fac rt WalkingCospan.left,
      hFt.fac rt WalkingCospan.right, ?_⟩
    intro m hm₁ hm₂
    apply PullbackCone.IsLimit.hom_ext hFt
    · exact hm₁.trans (hFt.fac rt WalkingCospan.left).symm
    · exact hm₂.trans (hFt.fac rt WalkingCospan.right).symm
  let mappedIso : mapped ≅ s.map F :=
    PullbackCone.ext (Iso.refl _)
      (by simp only [mapped, PullbackCone.map, PullbackCone.mk_fst,
        Iso.refl_hom, Category.id_comp])
      (by simp only [mapped, PullbackCone.map, PullbackCone.mk_snd,
        Iso.refl_hom, Category.id_comp])
  exact (IsLimit.equivIsoLimit mappedIso) hMapped

/-- Fixed-base pullback preservation descends from `Y` to a monic subobject `X ⟶ Y`.
Only source pullbacks over `X` are required, and no preservation-of-monomorphisms assumption
is needed. -/
theorem preservesPullbacksOverOfMonoBaseChange
    (F : C ⥤ D) {X Y : C} (i : X ⟶ Y)
    [∀ {A : C} (f : A ⟶ X), HasPullbacksAlong f]
    [Mono i] [PreservesPullbacksOver F Y] :
    PreservesPullbacksOver F X := by
  refine ⟨fun A B ↦ ?_⟩
  let : PreservesLimit (cospan (A.hom ≫ i) (B.hom ≫ i)) F :=
    PreservesPullbacksOver.preserves (F := F) (X := Y)
      (Over.mk (A.hom ≫ i)) (Over.mk (B.hom ≫ i))
  exact preservesPullback_of_mono_baseChange
    (X := X) (Y := Y) (A := A.left) (B := B.left)
    (hpres := PreservesPullbacksOver.preserves (F := F) (X := Y)
      (Over.mk (A.hom ≫ i)) (Over.mk (B.hom ≫ i)))
    F i A.hom B.hom

end CategoryTheory
