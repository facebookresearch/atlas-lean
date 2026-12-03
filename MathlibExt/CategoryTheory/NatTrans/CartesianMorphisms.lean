/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Morphisms with a Cartesian naturality square

For a natural transformation `α : F ⟶ G` between functors `F G : C ⥤ D`, the morphism property
`α.cartesianMorphisms` holds for `f : X ⟶ Y` when the naturality square of `α` at `f`, with top
edge `F.map f`, left edge `α.app X`, right edge `α.app Y` and bottom edge `G.map f`, is a pullback
square: `IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)`. Mathlib's
`NatTrans.Equifibered α` says that every morphism has this property.

The class contains the identities and is closed under composition, under retracts in the arrow
category, and under left cancellation: if `g` and `f ≫ g` have pullback naturality squares, so
does `f`. It contains every morphism between objects at which `α` is invertible, and it does not
change when `α` is composed with a natural isomorphism. A pullback square in `C` whose cospan is
preserved by `F` and by `G` carries the property from its right edge to its left edge, so the class
is stable under base change when `F` and `G` preserve pullbacks.

For a natural transformation `η : 𝟭 C ⟶ T`, a commutative square `u ≫ m = e ≫ v` with
`T.map e` invertible and `m : X ⟶ Y` in `η.cartesianMorphisms` has exactly one diagonal
`l : B ⟶ X` with `e ≫ l = u` and `l ≫ m = v`: the map into the pullback `X` with components `v`
and `η.app B ≫ inv (T.map e) ≫ T.map u`. No further hypothesis on `T` is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F G : C ⥤ D} (α : F ⟶ G)

/-- The morphisms `f : X ⟶ Y` of `C` whose naturality square for `α : F ⟶ G` is a pullback:
`IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)`. -/
def cartesianMorphisms : MorphismProperty C :=
  fun X Y f ↦ IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)

variable {α} in
/-- A morphism `f : X ⟶ Y` lies in `α.cartesianMorphisms` exactly when
`IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)`. -/
theorem cartesianMorphisms_iff {X Y : C} (f : X ⟶ Y) :
    α.cartesianMorphisms f ↔ IsPullback (F.map f) (α.app X) (α.app Y) (G.map f) :=
  Iff.rfl

/-- `α` is equifibered exactly when every morphism of `C` lies in `α.cartesianMorphisms`. -/
theorem equifibered_iff_cartesianMorphisms_eq_top :
    Equifibered α ↔ α.cartesianMorphisms = ⊤ := by
  constructor
  · intro h
    ext X Y f
    exact ⟨fun _ ↦ MorphismProperty.top_apply f, fun _ ↦ h f⟩
  · intro h X Y f
    have hf : α.cartesianMorphisms f := by
      rw [h]
      exact MorphismProperty.top_apply f
    exact hf

/-- If `α.app X` and `α.app Y` are isomorphisms, then every `f : X ⟶ Y` lies in
`α.cartesianMorphisms`. -/
theorem cartesianMorphisms_of_isIso_app {X Y : C} (f : X ⟶ Y) [IsIso (α.app X)]
    [IsIso (α.app Y)] : α.cartesianMorphisms f :=
  IsPullback.of_vert_isIso ⟨α.naturality f⟩

/-- The identities lie in `α.cartesianMorphisms`, and the class is closed under composition. -/
instance cartesianMorphisms_isMultiplicative : α.cartesianMorphisms.IsMultiplicative where
  id_mem X := by
    change IsPullback (F.map (𝟙 X)) (α.app X) (α.app X) (G.map (𝟙 X))
    rw [F.map_id, G.map_id]
    exact IsPullback.of_id_fst
  comp_mem f g hf hg := by
    change IsPullback (F.map (f ≫ g)) (α.app _) (α.app _) (G.map (f ≫ g))
    rw [F.map_comp, G.map_comp]
    exact hf.paste_horiz hg

/-- Left cancellation: if `g` and `f ≫ g` lie in `α.cartesianMorphisms`, then so does `f`. -/
instance cartesianMorphisms_hasOfPostcompProperty :
    α.cartesianMorphisms.HasOfPostcompProperty α.cartesianMorphisms where
  of_postcomp f g hg hfg := by
    change IsPullback (F.map (f ≫ g)) (α.app _) (α.app _) (G.map (f ≫ g)) at hfg
    rw [F.map_comp, G.map_comp] at hfg
    exact hfg.of_right (α.naturality f) hg

/-- A retract `f` of a morphism `g` in the arrow category lies in `α.cartesianMorphisms` when `g`
does. -/
instance cartesianMorphisms_isStableUnderRetracts :
    α.cartesianMorphisms.IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    change IsPullback (F.map g) (α.app Z) (α.app W) (G.map g) at hg
    change IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)
    obtain ⟨il, ir, rl, rr, hi, hr, hl, hrr⟩ : ∃ (il : X ⟶ Z) (ir : Y ⟶ W) (rl : Z ⟶ X)
        (rr : W ⟶ Y), il ≫ g = f ≫ ir ∧ rl ≫ f = g ≫ rr ∧ il ≫ rl = 𝟙 X ∧ ir ≫ rr = 𝟙 Y :=
      ⟨h.i.left, h.i.right, h.r.left, h.r.right, h.i_w, h.r_w, h.retract_left, h.retract_right⟩
    have hiF : F.map il ≫ F.map g = F.map f ≫ F.map ir := by
      rw [← F.map_comp, ← F.map_comp, hi]
    have hiG : G.map f ≫ G.map ir = G.map il ≫ G.map g := by
      rw [← G.map_comp, ← G.map_comp, hi]
    have hrF : F.map rl ≫ F.map f = F.map g ≫ F.map rr := by
      rw [← F.map_comp, ← F.map_comp, hr]
    have hlF : F.map il ≫ F.map rl = 𝟙 (F.obj X) := by
      rw [← F.map_comp, hl, F.map_id]
    have hrrF : F.map ir ≫ F.map rr = 𝟙 (F.obj Y) := by
      rw [← F.map_comp, hrr, F.map_id]
    have hlG : G.map il ≫ G.map rl = 𝟙 (G.obj X) := by
      rw [← G.map_comp, hl, G.map_id]
    refine IsPullback.mk' (α.naturality f) ?_ ?_
    · intro T φ φ' h₁ h₂
      have hφ : φ ≫ F.map il = φ' ≫ F.map il := by
        apply hg.hom_ext
        · rw [Category.assoc, Category.assoc, hiF, reassoc_of% h₁]
        · rw [Category.assoc, Category.assoc, α.naturality, reassoc_of% h₂]
      calc
        φ = (φ ≫ F.map il) ≫ F.map rl := by rw [Category.assoc, hlF, Category.comp_id]
        _ = (φ' ≫ F.map il) ≫ F.map rl := by rw [hφ]
        _ = φ' := by rw [Category.assoc, hlF, Category.comp_id]
    · intro T a b hab
      have hk : (a ≫ F.map ir) ≫ α.app W = (b ≫ G.map il) ≫ G.map g := by
        rw [Category.assoc, α.naturality, reassoc_of% hab, hiG, Category.assoc]
      refine ⟨hg.lift _ _ hk ≫ F.map rl, ?_, ?_⟩
      · rw [Category.assoc, hrF, hg.lift_fst_assoc, Category.assoc, hrrF, Category.comp_id]
      · rw [Category.assoc, α.naturality, hg.lift_snd_assoc, Category.assoc, hlG,
          Category.comp_id]

variable {α} in
/-- Base change along a pullback square preserved by `F` and `G`: if `sq : IsPullback f' g' g f`
and `F`, `G` preserve the limit of `cospan g f`, then `g ∈ α.cartesianMorphisms` implies
`g' ∈ α.cartesianMorphisms`. -/
theorem cartesianMorphisms.of_isPullback {X Y Y' S : C} {f : X ⟶ S} {g : Y ⟶ S}
    {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (sq : IsPullback f' g' g f)
    [PreservesLimit (cospan g f) F] [PreservesLimit (cospan g f) G]
    (hg : α.cartesianMorphisms g) : α.cartesianMorphisms g' := by
  change IsPullback (F.map g) (α.app Y) (α.app S) (G.map g) at hg
  change IsPullback (F.map g') (α.app Y') (α.app X) (G.map g')
  have outer := (sq.map F).flip.paste_vert hg
  rw [α.naturality f', α.naturality f] at outer
  exact outer.of_bot (α.naturality g') (sq.map G).flip

/-- If `F` and `G` preserve pullbacks, `α.cartesianMorphisms` is stable under base change. -/
instance cartesianMorphisms_isStableUnderBaseChange [PreservesLimitsOfShape WalkingCospan F]
    [PreservesLimitsOfShape WalkingCospan G] : α.cartesianMorphisms.IsStableUnderBaseChange where
  of_isPullback sq hg := cartesianMorphisms.of_isPullback sq hg

/-- Composing `α : F ⟶ G` with a natural isomorphism `β : G ⟶ H` does not change the class:
`(α ≫ β).cartesianMorphisms = α.cartesianMorphisms`. -/
theorem cartesianMorphisms_comp_of_isIso {H : C ⥤ D} (β : G ⟶ H) [IsIso β] :
    (α ≫ β).cartesianMorphisms = α.cartesianMorphisms := by
  ext X Y f
  have hβ : IsPullback (G.map f) (β.app X) (β.app Y) (H.map f) :=
    IsPullback.of_vert_isIso ⟨β.naturality f⟩
  change IsPullback (F.map f) (α.app X ≫ β.app X) (α.app Y ≫ β.app Y) (H.map f) ↔
    IsPullback (F.map f) (α.app X) (α.app Y) (G.map f)
  exact ⟨fun h ↦ h.of_bot (α.naturality f) hβ, fun h ↦ h.paste_vert hβ⟩

/-- Whiskering on the left by `H : B ⥤ C` pulls the class back along `H`:
`(whiskerLeft H α).cartesianMorphisms = α.cartesianMorphisms.inverseImage H`. -/
theorem cartesianMorphisms_whiskerLeft {B : Type u₃} [Category.{v₃} B] (H : B ⥤ C) :
    (Functor.whiskerLeft H α).cartesianMorphisms = α.cartesianMorphisms.inverseImage H :=
  rfl

section Lifting

variable {T : C ⥤ C} (η : 𝟭 C ⟶ T)
  {A B X Y : C} {e : A ⟶ B} {m : X ⟶ Y} {u : A ⟶ X} {v : B ⟶ Y}

/-- For a commutative square `u ≫ m = e ≫ v` with `T.map e` invertible,
`v ≫ η.app Y = (η.app B ≫ inv (T.map e) ≫ T.map u) ≫ T.map m`. -/
theorem liftOfCartesian_condition [IsIso (T.map e)] (sq : CommSq u e m v) :
    v ≫ η.app Y = (η.app B ≫ inv (T.map e) ≫ T.map u) ≫ T.map m := by
  have h : T.map u ≫ T.map m = T.map e ≫ T.map v := by
    rw [← T.map_comp, ← T.map_comp, sq.w]
  have hv : v ≫ η.app Y = η.app B ≫ T.map v := η.naturality v
  rw [hv, Category.assoc, Category.assoc, h, IsIso.inv_hom_id_assoc]

/-- For a commutative square `u ≫ m = e ≫ v` with `T.map e` invertible and
`IsPullback m (η.app X) (η.app Y) (T.map m)`, the map `B ⟶ X` into that pullback with
components `v` and `η.app B ≫ inv (T.map e) ≫ T.map u`. -/
def liftOfCartesian [IsIso (T.map e)] (hm : η.cartesianMorphisms m) (sq : CommSq u e m v) :
    B ⟶ X :=
  IsPullback.lift (P := X) hm v (η.app B ≫ inv (T.map e) ≫ T.map u)
    (liftOfCartesian_condition η sq)

/-- The diagonal `liftOfCartesian η hm sq` followed by `m` is `v`. -/
@[reassoc (attr := simp)]
theorem liftOfCartesian_comp [IsIso (T.map e)] (hm : η.cartesianMorphisms m)
    (sq : CommSq u e m v) : liftOfCartesian η hm sq ≫ m = v :=
  IsPullback.lift_fst (P := X) hm _ _ _

/-- The diagonal `liftOfCartesian η hm sq` followed by `η.app X` is
`η.app B ≫ inv (T.map e) ≫ T.map u`. -/
@[reassoc (attr := simp)]
theorem liftOfCartesian_comp_app [IsIso (T.map e)] (hm : η.cartesianMorphisms m)
    (sq : CommSq u e m v) : liftOfCartesian η hm sq ≫ η.app X = η.app B ≫ inv (T.map e) ≫ T.map u :=
  IsPullback.lift_snd (P := X) hm _ _ _

/-- A map `l : B ⟶ X` with `e ≫ l = u` and `l ≫ m = v` is the diagonal `liftOfCartesian η hm sq`. -/
theorem eq_liftOfCartesian [IsIso (T.map e)] (hm : η.cartesianMorphisms m) (sq : CommSq u e m v)
    (l : B ⟶ X) (hl₁ : e ≫ l = u) (hl₂ : l ≫ m = v) : l = liftOfCartesian η hm sq := by
  have hm' : IsPullback m (η.app X) (η.app Y) (T.map m) := hm
  apply hm'.hom_ext
  · exact hl₂.trans (liftOfCartesian_comp η hm sq).symm
  · have hTl : T.map l = inv (T.map e) ≫ T.map u := by
      rw [IsIso.eq_inv_comp, ← T.map_comp, hl₁]
    have hl : l ≫ η.app X = η.app B ≫ T.map l := η.naturality l
    rw [hl, hTl]
    exact (liftOfCartesian_comp_app η hm sq).symm

/-- The diagonal `liftOfCartesian η hm sq` satisfies `e ≫ liftOfCartesian η hm sq = u`. -/
@[reassoc (attr := simp)]
theorem comp_liftOfCartesian [IsIso (T.map e)] (hm : η.cartesianMorphisms m)
    (sq : CommSq u e m v) : e ≫ liftOfCartesian η hm sq = u := by
  have hm' : IsPullback m (η.app X) (η.app Y) (T.map m) := hm
  apply hm'.hom_ext
  · rw [Category.assoc, liftOfCartesian_comp]
    exact sq.w.symm
  · have he : e ≫ η.app B = η.app A ≫ T.map e := η.naturality e
    have hu : u ≫ η.app X = η.app A ≫ T.map u := η.naturality u
    rw [Category.assoc, liftOfCartesian_comp_app, reassoc_of% he, IsIso.hom_inv_id_assoc, hu]

/-- If `T.map e` is invertible and `m ∈ η.cartesianMorphisms`, every commutative square from `e`
to `m` has a diagonal; `eq_liftOfCartesian` shows that it is unique. -/
theorem hasLiftingProperty_of_cartesianMorphisms [IsIso (T.map e)]
    (hm : η.cartesianMorphisms m) : HasLiftingProperty e m :=
  ⟨fun sq ↦ ⟨⟨{ l := liftOfCartesian η hm sq
                fac_left := comp_liftOfCartesian η hm sq
                fac_right := liftOfCartesian_comp η hm sq }⟩⟩⟩

end Lifting

end CategoryTheory.NatTrans
