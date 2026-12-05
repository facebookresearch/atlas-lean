/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.InfinitesimalModalities
public import MathlibExt.CategoryTheory.Monad.CartesianFactorization

/-!
# Formally étale morphisms of an adjoint quadruple

Let `q : Adjunction.Quadruple L U I V` be an adjoint quadruple `L ⊣ U ⊣ I ⊣ V` with
`L I : R ⥤ C` and `U V : C ⥤ R`.

`q.formallyEtale` is the class of morphisms `f : X ⟶ Y` of `C` whose naturality square for the
unit of `U ⊣ I` is a pullback,
`IsPullback f (q.adj₂.unit.app X) (q.adj₂.unit.app Y) ((U ⋙ I).map f)`. It contains the
isomorphisms and is closed under composition, retracts, left cancellation and base change;
`U ⋙ I` preserves pullbacks as a right adjoint. A commutative square from a morphism inverted by
`U ⋙ I` to a morphism of `q.formallyEtale` has exactly one diagonal (`NatTrans.liftOfCartesian` and
`NatTrans.eq_liftOfCartesian`). If `I` is fully faithful and `C` has pullbacks, the morphisms
inverted by `U ⋙ I` and the class `q.formallyEtale` form a weak factorization system.

If `L` is fully faithful, `q.reducedFormallyEtale` is the class of morphisms `f : X ⟶ Y` of `R`
whose naturality square for `φ = q.leftTriple.leftToRight : L ⟶ I` is a pullback,
`IsPullback (L.map f) (φ.app X) (φ.app Y) (I.map f)`, where
`φ.app X = q.adj₂.unit.app (L.obj X) ≫ inv (I.map (q.adj₁.unit.app X))`. A morphism `f` lies in
this class exactly when `L.map f` lies in `q.formallyEtale`. The class contains the isomorphisms
and is closed under composition, retracts and left cancellation, and under base change along a
pullback square whose cospan `L` preserves.

These are the ordinary-category forms of statements in Schreiber, *Differential cohomology in a
cohesive infinity-topos*, arXiv:1310.7930v1: the transformation `φ : i_! → i_*` of
Definition 3.10.13, the formally étale morphisms of Definitions 3.10.16 and 3.10.19 and their
comparison in Remark 3.10.20, the factorization system of Proposition 3.10.23, and the stability
properties of Corollary 3.10.24 and Proposition 3.10.25, with `L, U, I, V` in the roles of
`i_!, i^*, i_*, i^!`. Pullbacks are ordinary pullbacks; no topos or infinity-categorical
structure is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Limits MorphismProperty

namespace CategoryTheory.Adjunction.Quadruple

universe v u v' u'

variable {C : Type u} [Category.{v} C] {R : Type u'} [Category.{v'} R]
  {L I : R ⥤ C} {U V : C ⥤ R} (q : Quadruple L U I V)

/-- The morphisms `f : X ⟶ Y` of `C` whose naturality square for the unit of `U ⊣ I` is a
pullback: `IsPullback f (q.adj₂.unit.app X) (q.adj₂.unit.app Y) ((U ⋙ I).map f)`. -/
abbrev formallyEtale : MorphismProperty C :=
  NatTrans.cartesianMorphisms q.adj₂.unit

/-- `q.formallyEtale` is stable under base change, since `U ⋙ I` preserves pullbacks as a right
adjoint. -/
instance formallyEtale_isStableUnderBaseChange : q.formallyEtale.IsStableUnderBaseChange := by
  have : U.IsRightAdjoint := q.adj₁.isRightAdjoint
  have : I.IsRightAdjoint := q.adj₂.isRightAdjoint
  infer_instance

/-- If `I` is fully faithful and `C` has pullbacks, the morphisms `e` with `(U ⋙ I).map e`
invertible and the class `q.formallyEtale` form a weak factorization system. A morphism
`f : X ⟶ Y` factors through the pullback of `q.adj₂.unit.app Y` and `(U ⋙ I).map f`, and the
lifts are unique by `NatTrans.eq_liftOfCartesian`. -/
instance isWeakFactorizationSystem_formallyEtale [I.Full] [I.Faithful] [HasPullbacks C] :
    IsWeakFactorizationSystem ((isomorphisms C).inverseImage (U ⋙ I)) q.formallyEtale :=
  Monad.isWeakFactorizationSystem_cartesianMorphisms q.infinitesimalShape

section Reduced

variable [L.Full] [L.Faithful]

/-- If `L` is fully faithful, the morphisms `f : X ⟶ Y` of `R` whose naturality square for
`φ = q.leftTriple.leftToRight : L ⟶ I` is a pullback, `IsPullback (L.map f) (φ.app X) (φ.app Y)
(I.map f)`, where `φ.app X = q.adj₂.unit.app (L.obj X) ≫ inv (I.map (q.adj₁.unit.app X))`. -/
abbrev reducedFormallyEtale : MorphismProperty R :=
  NatTrans.cartesianMorphisms q.leftTriple.leftToRight

/-- If `L` is fully faithful, a morphism `f` of `R` is in `q.reducedFormallyEtale` exactly when
`L.map f` is in `q.formallyEtale`. -/
theorem reducedFormallyEtale_iff {X Y : R} (f : X ⟶ Y) :
    q.reducedFormallyEtale f ↔ q.formallyEtale (L.map f) := by
  let φ := q.leftTriple.leftToRight
  have hX : φ.app X ≫ I.map (q.adj₁.unit.app X) = q.adj₂.unit.app (L.obj X) :=
    q.leftTriple.leftToRight_app_map_adj₁_unit_app X
  have hY : φ.app Y ≫ I.map (q.adj₁.unit.app Y) = q.adj₂.unit.app (L.obj Y) :=
    q.leftTriple.leftToRight_app_map_adj₁_unit_app Y
  have hu : f ≫ q.adj₁.unit.app Y = q.adj₁.unit.app X ≫ U.map (L.map f) :=
    q.adj₁.unit.naturality f
  have hsq : IsPullback (I.map f) (I.map (q.adj₁.unit.app X)) (I.map (q.adj₁.unit.app Y))
      (I.map (U.map (L.map f))) :=
    IsPullback.of_vert_isIso ⟨by rw [← I.map_comp, ← I.map_comp, hu]⟩
  change IsPullback (L.map f) (φ.app X) (φ.app Y) (I.map f) ↔
    IsPullback (L.map f) (q.adj₂.unit.app (L.obj X)) (q.adj₂.unit.app (L.obj Y))
      (I.map (U.map (L.map f)))
  rw [← hX, ← hY]
  exact ⟨fun h ↦ h.paste_vert hsq, fun h ↦ h.of_bot (φ.naturality f) hsq⟩

/-- Base change along a pullback square of `R` whose cospan `L` preserves: if `L` is fully
faithful, `sq : IsPullback f' g' g f` and `L` preserves the limit of `cospan g f`, then
`g ∈ q.reducedFormallyEtale` implies `g' ∈ q.reducedFormallyEtale`. The functor `I` preserves the
pullback as the right adjoint of `U`. -/
theorem reducedFormallyEtale_of_isPullback {X Y Y' S : R} {f : X ⟶ S} {g : Y ⟶ S}
    {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (sq : IsPullback f' g' g f) [PreservesLimit (cospan g f) L]
    (hg : q.reducedFormallyEtale g) : q.reducedFormallyEtale g' := by
  have : I.IsRightAdjoint := q.adj₂.isRightAdjoint
  exact NatTrans.cartesianMorphisms.of_isPullback sq hg

end Reduced

end CategoryTheory.Adjunction.Quadruple
