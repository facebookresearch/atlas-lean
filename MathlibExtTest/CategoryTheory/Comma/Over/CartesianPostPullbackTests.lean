/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comma.Over.CartesianPostPullback
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Tagging points by `true` is Cartesian even though it is not invertible. -/

noncomputable section

open CategoryTheory Limits Opposite

namespace CartesianPostPullbackTest

private abbrev F := 𝟭 (Type : Type 1)
private abbrev G : Type ⥤ Type := Types.binaryProductFunctor.obj Bool

private instance : PreservesLimitsOfShape WalkingCospan G := by
  let := prod_preservesConnectedLimits (J := WalkingCospan) Bool
  exact preservesLimitsOfShape_of_natIso (Types.binaryProductIsoProd.app Bool).symm

private def tag : F ⟶ G where
  app X := ↾fun x : X ↦ (true, x)
  naturality _ _ _ := rfl

example : ¬ Function.Surjective (tag.app Bool) := by
  intro surj
  obtain ⟨_, eq⟩ := surj (false, true)
  have tagEq := congrArg (fun value : Bool × Bool ↦ value.1) eq
  change true = false at tagEq
  cases tagEq

private theorem tag_cartesian : tag.Equifibered := by
  intro X Y arrow
  refine IsPullback.mk' (tag.naturality arrow) ?_ ?_
  · intro T first second _ equalTag
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg Prod.snd (ConcreteCategory.congr_hom equalTag t)
  · intro T top bot square
    refine ⟨↾fun t ↦ (bot t).2, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro t
      exact (congrArg Prod.snd (ConcreteCategory.congr_hom square t)).symm
    · apply ConcreteCategory.hom_ext
      intro t
      apply Prod.ext
      · have ht := congrArg (fun value : Bool × Y ↦ value.1)
          (ConcreteCategory.congr_hom square t)
        exact ht
      · rfl

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private def q : Fin 4 ⟶ Bool := ↾fun i ↦ i == 3
private abbrev A := Over.mk q
private abbrev σ := (Over.cartesianPostPullback tag tag_cartesian).1

private def cell (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (Over.post K).obj ((Over.pullback f).obj A) ⟶
      (Over.pullback (K.map f)).obj ((Over.post K).obj A) :=
  ((Over.postPullbackStrongTrans K).naturality f.op.toLoc).hom.toNatTrans.app A

private theorem cell_fst (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (cell K).left ≫ pullback.fst (K.map q) (K.map f) = K.map (pullback.fst q f) := by
  let := preservesPullbacksOverOfPreservesPullbacks K Bool
  exact overPostPullbackIso_hom_app_left_fst K f A

private theorem sigma_fst {X : Type} (E : Over X) :
    ((σ X).hom.app E).left ≫ pullback.fst (G.map E.hom) (tag.app X) = tag.app E.left :=
  (tag_cartesian E.hom).flip.isoPullback_hom_fst

private theorem flatten_fst {X Y Z : Type} (a : X ⟶ Y) (b : Y ⟶ Z) (E : Over Z) :
    ((Over.pullbackComp a b).inv.app E).left ≫ pullback.fst E.hom (a ≫ b) =
      pullback.fst ((Over.pullback b).obj E).hom a ≫ pullback.fst E.hom b := by
  rw [← Over.pullbackComp_hom_app_fst_fst a b E, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id_app, Over.id_left, Category.id_comp]
  rfl

private abbrev src := (Over.post F).obj ((Over.pullback f).obj A)
private abbrev A' := (Over.post G).obj A
private abbrev out := (Over.pullback (tag.app (Fin 3) ≫ G.map f)).obj A'

private def upper : src ⟶ out :=
  cell F ≫ (Over.pullback (F.map f)).map ((σ Bool).hom.app A) ≫
    (Over.pullbackComp (F.map f) (tag.app Bool)).inv.app A' ≫
    (Over.pullbackOfHomEqIso (tag.naturality f)).hom.app A'

private def lower : src ⟶ out :=
  (σ (Fin 3)).hom.app ((Over.pullback f).obj A) ≫ (Over.pullback (tag.app (Fin 3))).map (cell G) ≫
    (Over.pullbackComp (tag.app (Fin 3)) (G.map f)).inv.app A'

private def payload : out.left ⟶ G.obj A.left :=
  pullback.fst A'.hom (tag.app (Fin 3) ≫ G.map f)

private theorem upper_payload : upper.left ≫ payload = F.map (pullback.fst q f) ≫ tag.app _ := by
  simp only [upper, payload, Over.comp_left, Category.assoc]
  erw [Over.pullbackOfHomEqIso_hom_fst, flatten_fst,
    DependentBeckChevalley.overPullbackMap_fst_assoc, sigma_fst, reassoc_of% (cell_fst F)]
  rfl

private theorem lower_payload : lower.left ≫ payload = tag.app _ ≫ G.map (pullback.fst q f) := by
  simp only [lower, payload, Over.comp_left, Category.assoc]
  erw [flatten_fst, DependentBeckChevalley.overPullbackMap_fst_assoc,
    cell_fst, reassoc_of% (sigma_fst ((Over.pullback f).obj A))]
  rfl

private def point : PUnit ⟶ pullback q f :=
  pullback.lift (↾fun _ : PUnit ↦ (2 : Fin 4)) (↾fun _ : PUnit ↦ (0 : Fin 3)) (by rfl)

-- The two paths are evaluated separately, before using their coherence equation.
example : (point ≫ upper.left ≫ payload) PUnit.unit = (true, (2 : Fin 4)) ∧
    (point ≫ lower.left ≫ payload) PUnit.unit = (true, (2 : Fin 4)) ∧
    (point ≫ upper.left ≫ out.hom) PUnit.unit = (0 : Fin 3) ∧
    (point ≫ lower.left ≫ out.hom) PUnit.unit = (0 : Fin 3) := by
  have hp : point ≫ pullback.fst q f = (↾fun _ : PUnit ↦ (2 : Fin 4)) :=
    pullback.lift_fst _ _ _
  have hb : point ≫ pullback.snd q f = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
    pullback.lift_snd _ _ _
  have base : src.hom = pullback.snd q f := rfl
  rw [upper_payload, lower_payload, Over.w upper, Over.w lower, base, hb]
  constructor
  · change (point ≫ pullback.fst q f ≫ tag.app _) PUnit.unit = _
    rw [← Category.assoc, hp]
    rfl
  · refine ⟨?_, rfl, rfl⟩
    change (true, (point ≫ pullback.fst q f) PUnit.unit) = _
    rw [hp]
    rfl

namespace Noncartesian

private abbrev K : Type ⥤ Type := (Functor.const Type).obj (PUnit : Type)

private def erase : F ⟶ K where
  app X := ↾fun _ : X ↦ PUnit.unit
  naturality _ _ _ := rfl

private instance : PreservesLimitsOfShape WalkingCospan K where
  preservesLimit {_} :=
    { preserves := fun {_} _ ↦ ⟨{
        lift := fun _ ↦ ↾fun _ ↦ PUnit.unit
        fac := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim (α := PUnit) _ _
        uniq := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
          Subsingleton.elim (α := PUnit) _ _ }⟩ }

/-- Both functors preserve pullbacks, but the naturality square at the original base map
fails uniqueness: base labels `0` and `2` have equal images along both sides. -/
example : PreservesLimitsOfShape WalkingCospan F ∧ PreservesLimitsOfShape WalkingCospan K ∧
    ¬ erase.Equifibered := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro h
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ 0
  let y : PUnit ⟶ Fin 3 := ↾fun _ ↦ 2
  have hf : x ≫ F.map f = y ≫ F.map f := by rfl
  have he : x ≫ erase.app (Fin 3) = y ≫ erase.app (Fin 3) := by rfl
  have bad := congrArg (fun k : PUnit ⟶ Fin 3 ↦ k PUnit.unit) ((h f).hom_ext hf he)
  exact (by decide : (0 : Fin 3) ≠ 2) bad

private def mate {X : Type} (E : Over X) :
    (Over.post F).obj E ⟶ (Over.pullback (erase.app X)).obj ((Over.post K).obj E) :=
  ((Over.mapPullbackAdj (erase.app X)).homEquiv _ _) ((Over.postMap erase).app E)

private theorem mate_fst {X : Type} (E : Over X) :
    (mate E).left ≫ pullback.fst (K.map E.hom) (erase.app X) = erase.app E.left := by
  change pullback.lift (erase.app E.left) (F.map E.hom) (erase.naturality E.hom).symm ≫
    pullback.fst (K.map E.hom) (erase.app X) = _
  exact pullback.lift_fst _ _ _

private abbrev baseChange := (Over.pullback f).obj A
private abbrev collapsed := mate baseChange
private abbrev forgotten := (Over.pullback (erase.app (Fin 3))).obj ((Over.post K).obj baseChange)
private abbrev forgottenPayload := pullback.fst (K.map baseChange.hom) (erase.app (Fin 3))

private def otherPoint : PUnit ⟶ pullback q f :=
  pullback.lift (↾fun _ : PUnit ↦ (1 : Fin 4)) (↾fun _ : PUnit ↦ (0 : Fin 3)) (by rfl)

private theorem point_fst : point ≫ pullback.fst q f = (↾fun _ : PUnit ↦ (2 : Fin 4)) :=
  pullback.lift_fst _ _ _
private theorem other_fst : otherPoint ≫ pullback.fst q f = (↾fun _ : PUnit ↦ (1 : Fin 4)) :=
  pullback.lift_fst _ _ _
private theorem point_snd : point ≫ pullback.snd q f = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
  pullback.lift_snd _ _ _
private theorem other_snd : otherPoint ≫ pullback.snd q f = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
  pullback.lift_snd _ _ _

private theorem image_payload (p : PUnit ⟶ pullback q f) :
    p ≫ collapsed.left ≫ forgottenPayload = (↾fun _ : PUnit ↦ PUnit.unit) := by
  rw [mate_fst]
  rfl

private theorem image_base (p : PUnit ⟶ pullback q f) :
    p ≫ collapsed.left ≫ forgotten.hom = p ≫ pullback.snd q f := by
  rw [Over.w collapsed]
  rfl

/-- On the original base-change carrier the points have different payload projections.
After the native post-map mate, both payload projections are terminal and both base
projections still read `0`. -/
example : (point ≫ pullback.fst q f) PUnit.unit = (2 : Fin 4) ∧
    (otherPoint ≫ pullback.fst q f) PUnit.unit = (1 : Fin 4) ∧
    (point ≫ collapsed.left ≫ forgottenPayload) PUnit.unit = PUnit.unit ∧
    (otherPoint ≫ collapsed.left ≫ forgottenPayload) PUnit.unit = PUnit.unit ∧
    (point ≫ collapsed.left ≫ forgotten.hom) PUnit.unit = (0 : Fin 3) ∧
    (otherPoint ≫ collapsed.left ≫ forgotten.hom) PUnit.unit = (0 : Fin 3) := by
  rw [point_fst, other_fst, image_payload, image_payload, image_base, image_base, point_snd,
    other_snd]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The canonical comparison cannot be an isomorphism: the actual two projections
identify the two points, which the original payload projection distinguishes. -/
private theorem collapsed_not_iso : ¬ IsIso collapsed := by
  intro h
  let _ : IsIso collapsed.left := inferInstanceAs (IsIso ((Over.forget _).map collapsed))
  have same : point ≫ collapsed.left = otherPoint ≫ collapsed.left := by
    apply pullback.hom_ext
    · change (point ≫ collapsed.left) ≫ forgottenPayload =
        (otherPoint ≫ collapsed.left) ≫ forgottenPayload
      simp only [Category.assoc, image_payload]
    · change (point ≫ collapsed.left) ≫ forgotten.hom =
        (otherPoint ≫ collapsed.left) ≫ forgotten.hom
      simp only [Category.assoc, image_base, point_snd, other_snd]
  have he := (cancel_mono collapsed.left).mp same
  have bad := congrArg (fun p : PUnit ⟶ pullback q f ↦ (p ≫ pullback.fst q f) PUnit.unit) he
  rw [point_fst, other_fst] at bad
  exact (by decide : (2 : Fin 4) ≠ 1) bad

/-- No isomorphism between the original slice objects can have the prescribed projections. -/
example : ¬ ∃ e : src ≅ forgotten,
    e.hom.left ≫ forgottenPayload = erase.app baseChange.left := by
  rintro ⟨e, hf⟩
  have h : e.hom = collapsed := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact hf.trans (mate_fst baseChange).symm
    · exact (Over.w e.hom).trans (Over.w collapsed).symm
  exact collapsed_not_iso (h ▸ inferInstanceAs (IsIso e.hom))

end Noncartesian

end CartesianPostPullbackTest
