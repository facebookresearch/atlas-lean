/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicCompletionRefinements

/-!
# Restriction of formal torsors along pole-chart refinements

The two paths around the localization square induce the same action on each test scheme:
the canonical comparison between the tests is the identity on their common domain. Thus the
pullback-composition isomorphisms of sheaves lift to equivariant isomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open AffinoidTorsorAlgebraizationModels MeromorphicCompletionRefinements
open WittDiscTorsorModels

section

variable {B : Type} [CommRing B] {W X Y Z : Over (Spec (.of B))}
  (G : Over (Spec (.of B))) [GrpObj G]

-- A map between tests over the identity changes only the presentation of the structure map.
private theorem map_action_over_id (P : Action (topology B Z) (groupSheaf B G Z))
    {a b : W ⟶ Z} (i : Over.mk b ⟶ Over.mk a) (hi : i.left = 𝟙 W)
    (x : P.sheaf.obj.obj (op (Over.mk a)))
    (k : (groupSets (topology B Z) (groupSheaf B G Z)).obj.obj (op (Over.mk a))) :
    P.sheaf.obj.map i.op (P.action.app (op (Over.mk a)) (x, k)) =
      P.action.app (op (Over.mk b)) (P.sheaf.obj.map i.op x, k) := by
  have hab : a = b := by simpa [hi] using Over.w i
  subst b
  have hid : i = 𝟙 _ := Over.OverMorphism.ext hi
  subst i
  simp

private noncomputable def actionComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    actionPullback G g ⋙ actionPullback G f ≅ actionPullback G (f ≫ g) :=
  NatIso.ofComponents (fun P ↦
    let e := ((baseTopology B).overMapPullbackComp (Type 1) f g).app P.sheaf
    { hom := ⟨e.hom, fun T x k ↦
        map_action_over_id G P ((Over.mapComp f g).hom.app T.unop) rfl x k⟩
      inv := ⟨e.inv, fun T x k ↦
        map_action_over_id G P ((Over.mapComp f g).inv.app T.unop) rfl x k⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id })
    (fun u ↦ Subtype.ext (((baseTopology B).overMapPullbackComp (Type 1) f g).hom.naturality u.val))

private noncomputable def actionCongr {f g : X ⟶ Y} (h : f = g) :
    actionPullback G f ≅ actionPullback G g :=
  NatIso.ofComponents (fun P ↦
    let e := ((baseTopology B).overMapPullbackCongr (Type 1) h).app P.sheaf
    { hom := ⟨e.hom, fun T x k ↦
        map_action_over_id G P ((Over.mapCongr f g h).inv.app T.unop) rfl x k⟩
      inv := ⟨e.inv, fun T x k ↦
        map_action_over_id G P ((Over.mapCongr f g h).hom.app T.unop) rfl x k⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id })
    (fun u ↦ Subtype.ext (((baseTopology B).overMapPullbackCongr (Type 1) h).hom.naturality u.val))

end

/-- Restriction square for formal torsors: for a prime $p$, a field $E$, a map $d : D \to X$ of
$E$-spaces with a puncture `U` and a refinement $r$ of a pole chart `Q` by `Q'` with coefficient
refinement `R`, and a group scheme $G$ over $E$ whose torsors are preserved by fpqc pullback along
the completed coefficient map of $r$: a natural isomorphism between restricting a formal $G$-torsor
of `Q` to its generic part and then pulling back to the generic part of `Q'`, and reindexing it to
`Q'` and then restricting, whose underlying sheaf maps are the canonical pullback-composition
isomorphisms (`restrictionSheafSquare`). -/
public noncomputable def nativeRestrictionSquare (p : ℕ) [_hp : Fact p.Prime]
    (E : Type) [Field E] {X D : ESpace p E}
    (d : D ⟶ X) (U : Puncture p E d) (Q Q' : PoleChart p E d U)
    (r : PoleRefinement p E d U Q Q') (R : CoefficientRefinement p E d U Q Q' r)
    (G : Over (Spec (.of E))) [GrpObj G]
    (V : FpqcPreservesTorsors E G (positiveSchemeMap p E d U Q Q' r R)) :
    RestrictionSquare p E d U Q Q' r R G V where
  comparison := Functor.isoWhiskerLeft (torsorActions E G (MeromorphicHeckeModels.positiveScheme
    p E d U Q)) (actionComp G _ _ ≪≫ actionCongr G (localization_square p E d U Q Q' r R) ≪≫
      (actionComp G _ _).symm)
  underlying _ := rfl

end WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion
