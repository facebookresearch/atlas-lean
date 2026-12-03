/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Adjunction/PullbackAssociativityCoherence.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence

/-!
# Associativity of canonical pullback compositors

Both parenthesizations retain their limit-chosen pullback objects. Their component comparison is
Mathlib's `pullback.congrHom`, applied to the equality of base maps from associativity. Its
projection equations identify the three-stage canonical compositor through the three slice
adjunctions. Only pullbacks along the indicated arrows are required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section


open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C]

/-- For `h : f = g`, the natural isomorphism `Over.pullback f ≅ Over.pullback g` has underlying
component `pullback.congrHom rfl h : pullback E.hom f ≅ pullback E.hom g` at `E : Over B`.
These are the actual limit-chosen pullback objects, with the first leg `E.hom` unchanged. -/
def pullbackOfHomEqIso {A B : C} {f g : A ⟶ B} (h : f = g)
    [HasPullbacksAlong f] [HasPullbacksAlong g] :
    Over.pullback f ≅ Over.pullback g :=
  NatIso.ofComponents
    (fun E => Over.isoMk
      (pullback.congrHom (f₁ := E.hom) rfl h)
      (by simp [pullback.congrHom]))
    (by
      intro E E' k
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp [Over.pullback, pullback.congrHom, Category.assoc]
      · simp [Over.pullback, pullback.congrHom, Category.assoc])

/-- For `h : f = g` and `E : Over B`, the limit-chosen equal-arrow comparison satisfies
`((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.fst E.hom g = pullback.fst E.hom f`. -/
@[reassoc (attr := simp)]
theorem pullbackOfHomEqIso_hom_fst {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    (h : f = g) (E : Over B) :
    ((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.fst E.hom g =
      pullback.fst E.hom f := by
  simp [pullbackOfHomEqIso, pullback.congrHom]

/-- For `h : f = g` and `E : Over B`, the limit-chosen equal-arrow comparison satisfies
`((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.snd E.hom g = pullback.snd E.hom f`. -/
@[reassoc (attr := simp)]
theorem pullbackOfHomEqIso_hom_snd {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    (h : f = g) (E : Over B) :
    ((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.snd E.hom g =
      pullback.snd E.hom f :=
  Over.w ((pullbackOfHomEqIso h).hom.app E)

/-- For composable `f,g,k`, the natural isomorphism
`Over.pullback (f ≫ (g ≫ k)) ≅ Over.pullback ((f ≫ g) ≫ k)` uses
`pullbackOfHomEqIso (Category.assoc f g k).symm`, retaining both limit-chosen pullback objects. -/
def pullbackAssociator {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k] :
    Over.pullback (f ≫ (g ≫ k)) ≅ Over.pullback ((f ≫ g) ≫ k) :=
  pullbackOfHomEqIso (Category.assoc f g k).symm

private theorem pullbackOne_over_hom_ext {A B : C} (f : A ⟶ B)
    [HasPullbacksAlong f]
    (Z : Over B) {S : Over A} {a b : S ⟶ (Over.pullback f).obj Z}
    (h : a.left ≫ pullback.fst Z.hom f = b.left ≫ pullback.fst Z.hom f) : a = b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact (Over.w a).trans (Over.w b).symm

private theorem pullbackHomEquiv_symm_left {A B : C} (f : A ⟶ B)
    [HasPullbacksAlong f]
    (Z : Over B) (S : Over A) (a : S ⟶ (Over.pullback f).obj Z) :
    (((Over.mapPullbackAdj f).homEquiv S Z).symm a).left =
      a.left ≫ pullback.fst Z.hom f := by
  simp only [Adjunction.homEquiv_counit, Over.comp_left, Over.map_map_left,
    Over.mapPullbackAdj_counit_app, Over.homMk_left]

private theorem pullbackThree_over_hom_ext {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k]
    (Z : Over E) {S : Over A}
    {a b : S ⟶ (Over.pullback f).obj ((Over.pullback g).obj ((Over.pullback k).obj Z))}
    (h : a.left ≫
        pullback.fst (pullback.snd (pullback.snd Z.hom k) g) f ≫
          pullback.fst (pullback.snd Z.hom k) g ≫ pullback.fst Z.hom k =
      b.left ≫
        pullback.fst (pullback.snd (pullback.snd Z.hom k) g) f ≫
          pullback.fst (pullback.snd Z.hom k) g ≫ pullback.fst Z.hom k) : a = b := by
  apply pullbackOne_over_hom_ext f ((Over.pullback g).obj ((Over.pullback k).obj Z))
  let ag := ((Over.mapPullbackAdj f).homEquiv
    S ((Over.pullback g).obj ((Over.pullback k).obj Z))).symm a
  let bg := ((Over.mapPullbackAdj f).homEquiv
    S ((Over.pullback g).obj ((Over.pullback k).obj Z))).symm b
  have hg : ag = bg := by
    apply pullbackOne_over_hom_ext g ((Over.pullback k).obj Z)
    let ak := ((Over.mapPullbackAdj g).homEquiv
      ((Over.map f).obj S) ((Over.pullback k).obj Z)).symm ag
    let bk := ((Over.mapPullbackAdj g).homEquiv
      ((Over.map f).obj S) ((Over.pullback k).obj Z)).symm bg
    have hk : ak = bk := by
      apply pullbackOne_over_hom_ext k Z
      simpa only [ak, bk, ag, bg, pullbackHomEquiv_symm_left, Over.map_obj_left,
        Over.pullback_obj_hom, Category.assoc] using h
    simpa only [ak, bk, pullbackHomEquiv_symm_left] using congrArg (fun q => q.left) hk
  simpa only [ag, bg, pullbackHomEquiv_symm_left] using congrArg (fun q => q.left) hg


/-- For composable `f,g,k` and `Z` over their final codomain, the canonical compositors satisfy
`(Over.pullbackComp f (g ≫ k)).hom.app Z ≫
(Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) =
(pullbackAssociator f g k).hom.app Z ≫ (Over.pullbackComp (f ≫ g) k).hom.app Z ≫
(Over.pullbackComp f g).hom.app ((Over.pullback k).obj Z)`.
Every pullback object and compositor here is Mathlib's limit-chosen one. -/
theorem pullbackComp_associativity {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k]
    (Z : Over E) :
    (Over.pullbackComp f (g ≫ k)).hom.app Z ≫
        (Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) =
      (pullbackAssociator f g k).hom.app Z ≫
        (Over.pullbackComp (f ≫ g) k).hom.app Z ≫
          (Over.pullbackComp f g).hom.app ((Over.pullback k).obj Z) := by
  apply pullbackThree_over_hom_ext f g k Z
  simp only [Over.comp_left, Category.assoc]
  erw [CategoryTheory.DependentBeckChevalley.overPullbackMap_fst_assoc (f := f)
    ((Over.pullbackComp g k).hom.app Z)
    (pullback.fst (pullback.snd Z.hom k) g ≫ pullback.fst Z.hom k)]
  erw [Over.pullbackComp_hom_app_fst_fst g k Z]
  erw [Over.pullbackComp_hom_app_fst_fst f (g ≫ k) Z]
  erw [Over.pullbackComp_hom_app_fst_fst_assoc f g ((Over.pullback k).obj Z)
    (pullback.fst Z.hom k)]
  erw [Over.pullbackComp_hom_app_fst_fst (f ≫ g) k Z]
  exact (pullbackOfHomEqIso_hom_fst (Category.assoc f g k).symm Z).symm

end CategoryTheory.Over
