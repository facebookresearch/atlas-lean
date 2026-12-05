/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.FixedPointsReflective
public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal

/-!
# Exponentials of fixed objects of an idempotent monad

Let `T` be a monad with invertible multiplication on a Cartesian monoidal category `C`, and let
`Y` be fixed by `T`, that is, `T.η.app Y` is invertible.

* If `A` is closed and `prodComparison T.toFunctor A (A ⟹ Y)` is invertible, then `A ⟹ Y` is
  fixed (`Monad.isIso_unit_app_ihom`).
* If `X` and `T.obj X` are closed and `prodComparison T.toFunctor X W` and
  `prodComparison T.toFunctor (T.obj X) W` are invertible for every `W`, then precomposition with
  the unit, `(pre (T.η.app X)).app Y : (T.obj X ⟹ Y) ⟶ (X ⟹ Y)`, is an isomorphism
  (`Monad.isIso_pre_unit_app`).
* If `B` is fixed, `B.obj` is closed and `B.obj ⟹ Y.obj` is fixed for every fixed `Y` (by the
  first item, this holds when `prodComparison T.toFunctor B.obj Z` is invertible for every `Z`),
  then `B` is closed in `T.FixedPoints`, with right adjoint `Y ↦ B.obj ⟹ Y.obj`, unit
  `ihom.coev` and counit `ihom.ev` of `C` (`Monad.fixedPointsClosed`).

Only the closed objects named in each statement are assumed to be closed. When `C` is Cartesian
closed and `T.toFunctor` preserves binary products, `T.fixedPointInclusion` is an
`ExponentialIdeal`, so Mathlib's constructions for reflective exponential ideals, such as
`cartesianClosedOfReflective'`, apply to it.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (T : Monad C)

/-- The unit at `A ⊗ B` followed by the product comparison is the product of the units. -/
@[reassoc]
private theorem unit_app_tensor_comp_prodComparison (A B : C) :
    T.η.app (A ⊗ B) ≫ prodComparison T.toFunctor A B = T.η.app A ⊗ₘ T.η.app B := by
  have h₁ := T.η.naturality (fst A B)
  have h₂ := T.η.naturality (snd A B)
  dsimp at h₁ h₂
  ext
  · rw [Category.assoc, prodComparison_fst, ← h₁, tensorHom_fst]
    rfl
  · rw [Category.assoc, prodComparison_snd, ← h₂, tensorHom_snd]
    rfl

variable [IsIso T.μ]

/-- Let `T` be a monad with invertible multiplication on a Cartesian monoidal category, let `A` be
closed and let `Y` be fixed by `T`. If `prodComparison T.toFunctor A (A ⟹ Y)` is invertible, then
`A ⟹ Y` is fixed by `T`: `T.η.app ((ihom A).obj Y)` is invertible. -/
@[instance]
theorem isIso_unit_app_ihom (A Y : C) [Closed A] [IsIso (T.η.app Y)]
    [IsIso (prodComparison T.toFunctor A ((ihom A).obj Y))] :
    IsIso (T.η.app ((ihom A).obj Y)) := by
  let r : T.obj ((ihom A).obj Y) ⟶ (ihom A).obj Y :=
    curry (T.η.app A ▷ _ ≫ inv (prodComparison T.toFunctor A ((ihom A).obj Y)) ≫
      T.map ((ihom.ev A).app Y) ≫ inv (T.η.app Y))
  have hr : T.η.app ((ihom A).obj Y) ≫ r = 𝟙 ((ihom A).obj Y) := by
    apply uncurry_injective
    have key := unit_app_tensor_comp_prodComparison T A ((ihom A).obj Y)
    have hn : (ihom.ev A).app Y ≫ T.η.app Y =
        T.η.app (A ⊗ (ihom A).obj Y) ≫ T.map ((ihom.ev A).app Y) :=
      T.η.naturality ((ihom.ev A).app Y)
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    dsimp only [Functor.id_obj] at key ⊢
    rw [whisker_exchange_assoc, ← tensorHom_def_assoc, ← reassoc_of% key,
      IsIso.hom_inv_id_assoc, reassoc_of% hn.symm, IsIso.hom_inv_id, Category.comp_id]
  have : IsSplitMono (T.η.app ((ihom A).obj Y)) := IsSplitMono.mk' ⟨r, hr⟩
  exact (T.isSplitMono_iff_isIso_unit _).1 this

/-- Let `T` be a monad with invertible multiplication on a Cartesian monoidal category, let `X` and
`T.obj X` be closed, let `Y` be fixed by `T`, and suppose that `prodComparison T.toFunctor X W` and
`prodComparison T.toFunctor (T.obj X) W` are invertible for every `W`. Then precomposition with
the unit, `(pre (T.η.app X)).app Y : (T.obj X ⟹ Y) ⟶ (X ⟹ Y)`, is an isomorphism. -/
@[instance]
theorem isIso_pre_unit_app (X Y : C) [Closed X] [Closed (T.obj X)] [IsIso (T.η.app Y)]
    [∀ W, IsIso (prodComparison T.toFunctor X W)]
    [∀ W, IsIso (prodComparison T.toFunctor (T.obj X) W)] :
    IsIso ((pre (B := X) (T.η.app X)).app Y) := by
  refine isIso_of_yoneda_map_bijective _ fun W ↦ ?_
  have : IsIso (T.η.app (T.obj X)) := isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)
  have hW : IsIso (T.map (T.η.app X ▷ W)) := by
    have h : T.map (T.η.app X ▷ W) = prodComparison T.toFunctor X W ≫
        T.η.app (T.obj X) ▷ T.obj W ≫ inv (prodComparison T.toFunctor (T.obj X) W) := by
      rw [← T.map_unit_app, ← Category.assoc, IsIso.eq_comp_inv]
      exact prodComparison_natural_whiskerRight T.toFunctor (T.η.app X)
    rw [h]
    infer_instance
  have hb := T.fixedPointProperty_le_isLocal Y (inferInstanceAs (IsIso (T.η.app Y)))
    (T.η.app X ▷ W) hW
  have he : (fun x : W ⟶ (ihom (T.obj X)).obj Y ↦ x ≫ (pre (B := X) (T.η.app X)).app Y) =
      (ihom.adjunction X).homEquiv W Y ∘ (fun g ↦ T.η.app X ▷ W ≫ g) ∘
        ((ihom.adjunction (T.obj X)).homEquiv W Y).symm := by
    funext x
    dsimp only [Function.comp_apply]
    rw [homEquiv_apply_eq, homEquiv_symm_apply_eq]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
  rw [he]
  exact (Equiv.bijective _).comp (hb.comp (Equiv.bijective _))

/-- Let `T` be a monad with invertible multiplication on a Cartesian closed category `C`. If
`T.toFunctor` preserves binary products, then `T.fixedPointInclusion` is an exponential ideal:
`A ⟹ Y.obj` is fixed by `T` for every `A : C` and every fixed object `Y`. -/
@[instance]
theorem fixedPointInclusion_exponentialIdeal [MonoidalClosed C]
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) T.toFunctor] :
    ExponentialIdeal T.fixedPointInclusion :=
  .mk' _ fun Y A ↦ ⟨⟨(ihom A).obj Y.obj, T.isIso_unit_app_ihom A Y.obj⟩, ⟨Iso.refl _⟩⟩

/-- Let `T` be a monad with invertible multiplication on a Cartesian monoidal category `C`, and let
`B` be a fixed object of `T` such that `B.obj` is closed in `C` and `B.obj ⟹ Y.obj` is fixed by
`T` for every fixed object `Y` (hypothesis `h`). Then `B` is closed in `T.FixedPoints`,
with the Cartesian monoidal structure of `C`: `ihom B` sends a fixed object `Y` to `B.obj ⟹ Y.obj`
and a morphism `f` to `(ihom B.obj).map f.hom`. The adjunction is the restriction
(`Adjunction.restrictFullyFaithful`) of `ihom.adjunction B.obj` along the inclusion of the fixed
objects; its unit at `Y` has carrier `(ihom.coev B.obj).app Y.obj`, and its counit at `Y` has
carrier `(ihom.ev B.obj).app Y.obj`. -/
@[instance_reducible]
def fixedPointsClosed (B : T.FixedPoints) [Closed B.obj]
    (h : ∀ Y : T.FixedPoints, T.fixedPointProperty ((ihom B.obj).obj Y.obj)) : Closed B where
  rightAdj := T.fixedPointProperty.lift (T.fixedPointInclusion ⋙ ihom B.obj) fun Y ↦ h Y
  adj := (ihom.adjunction B.obj).restrictFullyFaithful T.fixedPointProperty.fullyFaithfulι
    T.fixedPointProperty.fullyFaithfulι (Iso.refl _) (Iso.refl _)

variable (B : T.FixedPoints) [Closed B.obj]
  (h : ∀ Y : T.FixedPoints, T.fixedPointProperty ((ihom B.obj).obj Y.obj))

/-- The unit of `T.fixedPointsClosed B h` at a fixed object `Y` has carrier
`(ihom.coev B.obj).app Y.obj`. -/
@[simp]
theorem fixedPointsClosed_unit_app_hom (Y : T.FixedPoints) :
    ((T.fixedPointsClosed B h).adj.unit.app Y).hom = (ihom.coev B.obj).app Y.obj := by
  change T.fixedPointProperty.ι.map (((ihom.adjunction B.obj).restrictFullyFaithful
    T.fixedPointProperty.fullyFaithfulι T.fixedPointProperty.fullyFaithfulι (L := tensorLeft B)
    (R := (T.fixedPointsClosed B h).rightAdj) (Iso.refl _) (Iso.refl _)).unit.app Y) = _
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp

/-- The counit of `T.fixedPointsClosed B h` at a fixed object `Y` has carrier
`(ihom.ev B.obj).app Y.obj`. -/
@[simp]
theorem fixedPointsClosed_counit_app_hom (Y : T.FixedPoints) :
    ((T.fixedPointsClosed B h).adj.counit.app Y).hom = (ihom.ev B.obj).app Y.obj := by
  change T.fixedPointProperty.ι.map (((ihom.adjunction B.obj).restrictFullyFaithful
    T.fixedPointProperty.fullyFaithfulι T.fixedPointProperty.fullyFaithfulι (L := tensorLeft B)
    (R := (T.fixedPointsClosed B h).rightAdj) (Iso.refl _) (Iso.refl _)).counit.app Y) = _
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  change 𝟙 _ ≫ B.obj ◁ 𝟙 ((ihom B.obj).obj Y.obj) ≫ (ihom.ev B.obj).app Y.obj = _
  simp

/-- The Hom equivalence of `T.fixedPointsClosed B h` sends `f : B ⊗ Y ⟶ Z` to the morphism with
carrier `curry f.hom`. -/
theorem fixedPointsClosed_homEquiv_apply_hom {Y Z : T.FixedPoints} (f : B ⊗ Y ⟶ Z) :
    ((T.fixedPointsClosed B h).adj.homEquiv Y Z f).hom = curry f.hom := by
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom,
    fixedPointsClosed_unit_app_hom]
  rfl

/-- The inverse Hom equivalence of `T.fixedPointsClosed B h` sends
`g : Y ⟶ (T.fixedPointsClosed B h).rightAdj.obj Z` to the morphism with carrier
`uncurry g.hom`. -/
theorem fixedPointsClosed_homEquiv_symm_apply_hom {Y Z : T.FixedPoints}
    (g : Y ⟶ (T.fixedPointsClosed B h).rightAdj.obj Z) :
    (((T.fixedPointsClosed B h).adj.homEquiv Y Z).symm g).hom = uncurry g.hom := by
  rw [Adjunction.homEquiv_counit, ObjectProperty.FullSubcategory.comp_hom,
    fixedPointsClosed_counit_app_hom]
  rfl

end CategoryTheory.Monad
