/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Adjunction/CanonicalPullbackSquareCoherence.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.DependentBeckChevalley

/-!
# Identity and composition of chosen pullback squares

These are component equations for `Over.pullbackId`, `Over.pullbackComp` and
`DependentBeckChevalley.chosenPullbackSquare`. The horizontal pullbacks and compositors are
Mathlib's limit-chosen ones; vertical pullback functors may be selected by the caller. The
chosen-square identity and composition laws need only commutative squares and the indicated
pullbacks along arrows. The equations use the actual adjunction counits and pullback projections.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] hasPullback_of_right_iso

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C]

/-- For composable `f : X ⟶ Y`, `g : Y ⟶ Z` and `E : Over Z`, the canonical compositor
`c := ((Over.pullbackComp f g).hom.app E).left` satisfies
`c ≫ pullback.fst (pullback.snd E.hom g) f ≫ pullback.fst E.hom g =
pullback.fst E.hom (f ≫ g)`. All three pullback presentations are limit-chosen. -/
@[reassoc (attr := simp)]
theorem pullbackComp_hom_app_fst_fst {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    (E : Over Z) :
    ((Over.pullbackComp f g).hom.app E).left ≫
        pullback.fst (pullback.snd E.hom g) f ≫ pullback.fst E.hom g =
      pullback.fst E.hom (f ≫ g) := by
  simp [Over.pullbackComp, Over.mapComp]

/-- For `E : Over X`, the limit-chosen identity-pullback comparison satisfies
`(Over.pullbackId.hom.app E).left = pullback.fst E.hom (𝟙 X)`. -/
theorem pullbackId_hom_app_left {X : C} (E : Over X) :
    (Over.pullbackId.hom.app E).left = pullback.fst E.hom (𝟙 X) := by
  simp [Over.pullbackId, Over.mapId]

end CategoryTheory.Over

namespace CategoryTheory.DependentBeckChevalley

universe v u

variable {C : Type u} [Category.{v} C]

/-- For a selected pullback along `eta` and a slice arrow `k : E ⟶ E'`,
`((ChosenPullbacksAlong.pullback eta).map k).left ≫ ChosenPullbacksAlong.fst E'.hom eta =
ChosenPullbacksAlong.fst E.hom eta ≫ k.left`. This is naturality of its actual first projection. -/
@[reassoc (attr := simp)]
theorem chosenPullbackMap_fst {X Y : C} (eta : X ⟶ Y)
    [pbEta : ChosenPullbacksAlong eta] {E E' : Over Y} (k : E ⟶ E') :
    ((ChosenPullbacksAlong.pullback (self := pbEta) eta).map k).left ≫
        ChosenPullbacksAlong.fst E'.hom eta =
      ChosenPullbacksAlong.fst E.hom eta ≫ k.left := by
  have h := (ChosenPullbacksAlong.mapPullbackAdj (self := pbEta) eta).counit.naturality k
  simpa only [Functor.comp_map, Functor.id_map, Over.comp_left, Over.map_map_left,
    ChosenPullbacksAlong.fst, ChosenPullbacksAlong.fst'] using!
    congrArg (fun q => q.left) h

/-- For a commutative square `h` and `E : Over Y`, let
`q := ((chosenPullbackSquare h).inv.app E).left`. The inverse comparison satisfies
`q ≫ pullback.fst ((ChosenPullbacksAlong.pullback eta).obj E).hom i ≫
ChosenPullbacksAlong.fst E.hom eta =
ChosenPullbacksAlong.fst ((Over.pullback g).obj E).hom eta' ≫ pullback.fst E.hom g`.
The vertical pullbacks are selected by the caller and the horizontal ones are limit-chosen. -/
@[reassoc (attr := simp)]
theorem chosenPullbackSquare_inv_app_fst_fst
    {X' X Y' Y : C} {i : X' ⟶ X} {eta' : X' ⟶ Y'} {eta : X ⟶ Y} {g : Y' ⟶ Y}
    [pbEta : ChosenPullbacksAlong eta] [pbEta' : ChosenPullbacksAlong eta']
    [HasPullbacksAlong g] [HasPullbacksAlong i]
    (h : CommSq i eta' eta g) (E : Over Y) :
    ((chosenPullbackSquare h).inv.app E).left ≫
        pullback.fst ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i ≫
          ChosenPullbacksAlong.fst E.hom eta =
      ChosenPullbacksAlong.fst ((Over.pullback g).obj E).hom eta' ≫
        pullback.fst E.hom g := by
  simp [chosenPullbackSquare, pullbackSquare, pullbackSquareApp, Category.assoc,
    pullbackSquareInv_fst_fst]
  have first := ChosenPullbacksAlong.pullbackIsoOverPullback_hom_app_comp_fst
    (g := eta') ((Over.pullback g).obj E)
  simpa only [Category.assoc] using!
    congrArg (fun f => f ≫ pullback.fst E.hom g) first

/-- Equality of maps into a chosen pullback is determined by the whole canonical first
projection: for `a b : S ⟶ (ChosenPullbacksAlong.pullback eta).obj E` in `Over X`,
`a.left ≫ ChosenPullbacksAlong.fst E.hom eta =
b.left ≫ ChosenPullbacksAlong.fst E.hom eta` implies `a = b`.
The pullback along `eta` is selected. -/
theorem chosenPullback_over_hom_ext {X Y : C} (eta : X ⟶ Y)
    [pbEta : ChosenPullbacksAlong eta] (E : Over Y) {S : Over X}
    {a b : S ⟶ (ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E}
    (h : a.left ≫ ChosenPullbacksAlong.fst E.hom eta =
      b.left ≫ ChosenPullbacksAlong.fst E.hom eta) : a = b := by
  apply ((ChosenPullbacksAlong.mapPullbackAdj (self := pbEta) eta).homEquiv S E).symm.injective
  apply Over.OverMorphism.ext
  simpa only [Adjunction.homEquiv_counit, Over.comp_left, Over.map_map_left,
    ChosenPullbacksAlong.fst, ChosenPullbacksAlong.fst'] using! h

/-- Maps `a,b` in `Over X''` into `j* (i* (eta* E))` are equal when
`a.left ≫ π₁ ≫ π₁ ≫ ChosenPullbacksAlong.fst E.hom eta =
b.left ≫ π₁ ≫ π₁ ≫ ChosenPullbacksAlong.fst E.hom eta`.
Here the two `π₁` are the first projections of the indicated limit-chosen pullbacks along `j`
and `i`; `eta*` is the caller's selected pullback functor. -/
theorem pullbackTwiceChosen_over_hom_ext
    {X'' X' X Y : C} (j : X'' ⟶ X') (i : X' ⟶ X) (eta : X ⟶ Y)
    [HasPullbacksAlong j] [HasPullbacksAlong i]
    [pbEta : ChosenPullbacksAlong eta] (E : Over Y) {S : Over X''}
    {a b : S ⟶ (Over.pullback j).obj
      ((Over.pullback i).obj ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E))}
    (h : a.left ≫
        pullback.fst
          (pullback.snd ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i) j ≫
          pullback.fst ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i ≫
            ChosenPullbacksAlong.fst E.hom eta =
      b.left ≫
        pullback.fst
          (pullback.snd ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i) j ≫
          pullback.fst ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i ≫
            ChosenPullbacksAlong.fst E.hom eta) : a = b := by
  let adj := (Over.mapPullbackAdj j).comp
    ((Over.mapPullbackAdj i).comp
      (ChosenPullbacksAlong.mapPullbackAdj (self := pbEta) eta))
  apply (adj.homEquiv S E).symm.injective
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  apply Over.OverMorphism.ext
  have counit : (adj.counit.app E).left =
      pullback.fst
        (pullback.snd ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i) j ≫
      pullback.fst ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i ≫
      ((ChosenPullbacksAlong.mapPullbackAdj (self := pbEta) eta).counit.app E).left := by
    simp [adj, Adjunction.comp_counit_app]
  simp only [Over.comp_left, Functor.comp_map, Over.map_map_left, counit]
  simpa only [ChosenPullbacksAlong.fst, ChosenPullbacksAlong.fst', Category.assoc] using! h

/-- For horizontally composable commutative squares `si,sj` and `E : Over Y`,
the inverse selected-square comparisons satisfy
`(chosenPullbackSquare (sj.horiz_comp si)).inv.app E ≫
(Over.pullbackComp j i).hom.app ((ChosenPullbacksAlong.pullback eta).obj E) =
(ChosenPullbacksAlong.pullback eta'').map ((Over.pullbackComp h g).hom.app E) ≫
(chosenPullbackSquare sj).inv.app ((Over.pullback g).obj E) ≫
(Over.pullback j).map ((chosenPullbackSquare si).inv.app E)`.
Vertical pullbacks are selected; horizontal pullbacks and their compositors are limit-chosen. -/
theorem chosenPullbackSquare_comp_inv_app
    {X'' X' X Y'' Y' Y : C}
    {j : X'' ⟶ X'} {i : X' ⟶ X}
    {eta'' : X'' ⟶ Y''} {eta' : X' ⟶ Y'} {eta : X ⟶ Y}
    {h : Y'' ⟶ Y'} {g : Y' ⟶ Y}
    [pbEta : ChosenPullbacksAlong eta] [pbEta' : ChosenPullbacksAlong eta']
    [pbEta'' : ChosenPullbacksAlong eta'']
    [HasPullbacksAlong j] [HasPullbacksAlong i]
    [HasPullbacksAlong h] [HasPullbacksAlong g]
    (si : CommSq i eta' eta g) (sj : CommSq j eta'' eta' h) (E : Over Y) :
    ((chosenPullbackSquare (sj.horiz_comp si)).inv.app E) ≫
        (Over.pullbackComp j i).hom.app
          ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E) =
      (ChosenPullbacksAlong.pullback (self := pbEta'') eta'').map
          ((Over.pullbackComp h g).hom.app E) ≫
        (chosenPullbackSquare sj).inv.app ((Over.pullback g).obj E) ≫
          (Over.pullback j).map ((chosenPullbackSquare si).inv.app E) := by
  apply pullbackTwiceChosen_over_hom_ext j i eta E
  simp only [Over.comp_left, Category.assoc]
  erw [Over.pullbackComp_hom_app_fst_fst_assoc j i
    ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E)
    (ChosenPullbacksAlong.fst E.hom eta)]
  erw [chosenPullbackSquare_inv_app_fst_fst (sj.horiz_comp si) E]
  symm
  erw [overPullbackMap_fst_assoc (f := j) ((chosenPullbackSquare si).inv.app E)
    (pullback.fst ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E).hom i ≫
      ChosenPullbacksAlong.fst E.hom eta)]
  erw [chosenPullbackSquare_inv_app_fst_fst si E]
  erw [chosenPullbackSquare_inv_app_fst_fst_assoc sj ((Over.pullback g).obj E)
    (pullback.fst E.hom g)]
  erw [chosenPullbackMap_fst_assoc eta'' ((Over.pullbackComp h g).hom.app E)
    (pullback.fst ((Over.pullback g).obj E).hom h ≫ pullback.fst E.hom g)]
  exact congrArg
    (fun f => ChosenPullbacksAlong.fst ((Over.pullback (h ≫ g)).obj E).hom eta'' ≫ f)
    (Over.pullbackComp_hom_app_fst_fst h g E)

/-- For the commutative identity square on `eta` and `E : Over Y`,
`(chosenPullbackSquare s).inv.app E ≫
Over.pullbackId.hom.app ((ChosenPullbacksAlong.pullback eta).obj E) =
(ChosenPullbacksAlong.pullback eta).map (Over.pullbackId.hom.app E)`.
The vertical pullback is selected and both identity-pullback comparisons are limit-chosen. -/
theorem chosenPullbackSquare_id_inv_app
    {X Y : C} (eta : X ⟶ Y) [pbEta : ChosenPullbacksAlong eta]
    (s : CommSq (𝟙 X) eta eta (𝟙 Y)) (E : Over Y) :
    (chosenPullbackSquare s).inv.app E ≫
        Over.pullbackId.hom.app ((ChosenPullbacksAlong.pullback (self := pbEta) eta).obj E) =
      (ChosenPullbacksAlong.pullback (self := pbEta) eta).map
        (Over.pullbackId.hom.app E) := by
  apply chosenPullback_over_hom_ext eta E
  simp only [Over.comp_left, Category.assoc, Over.pullbackId_hom_app_left,
    chosenPullbackSquare_inv_app_fst_fst]
  simpa only [Over.pullbackId_hom_app_left] using!
    (chosenPullbackMap_fst eta (Over.pullbackId.hom.app E)).symm

end CategoryTheory.DependentBeckChevalley
