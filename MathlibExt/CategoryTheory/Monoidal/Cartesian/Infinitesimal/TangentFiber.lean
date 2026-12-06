/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Tangent

/-!
# Tangent fibers over generalized points

For a closed object `D` with point `zero` in a Cartesian monoidal category, a generalized point
`x : S ⟶ M` pulls back the tangent projection `M^D ⟶ M` to a family over `S`. Only the pullbacks
being used need to exist. A map from a probe `P` to this family over `k : P ⟶ S` is a map
`D ⊗ P ⟶ M` whose value at `zero` is `k ≫ x`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D) {S M : C}

/-- The tangent fiber family over `x : S ⟶ M` is the chosen pullback of `M^D ⟶ M` along `x`. -/
abbrev fiber (x : S ⟶ M) [HasPullback ((projection zero).app M) x] : C :=
  pullback ((projection zero).app M) x

/-- The projection of the fiber family to its tangent-path object `M^D`. -/
abbrev fiberPath (x : S ⟶ M) [HasPullback ((projection zero).app M) x] :
    fiber zero x ⟶ (ihom D).obj M := pullback.fst _ _

/-- The projection of the fiber family to its parameter space `S`. -/
abbrev fiberBase (x : S ⟶ M) [HasPullback ((projection zero).app M) x] :
    fiber zero x ⟶ S := pullback.snd _ _

/-- For a square `x ≫ f = k ≫ y`, the map of chosen tangent fibers acts by postcomposition
with `f` on paths and by `k` on their base parameters. -/
def fiberMap {S' N : C} {x : S ⟶ M} {y : S' ⟶ N} (k : S ⟶ S') (f : M ⟶ N)
    (h : x ≫ f = k ≫ y) [HasPullback ((projection zero).app M) x]
    [HasPullback ((projection zero).app N) y] : fiber zero x ⟶ fiber zero y :=
  pullback.lift (fiberPath zero x ≫ (ihom D).map f) (fiberBase zero x ≫ k) (by
    rw [Category.assoc, (projection zero).naturality f, Functor.id_map, ← Category.assoc,
      pullback.condition, Category.assoc, h, Category.assoc])

/-- The path projection of the tangent fiber map is the original path followed by `f`. -/
@[reassoc (attr := simp)]
theorem fiberMap_path {S' N : C} {x : S ⟶ M} {y : S' ⟶ N} (k : S ⟶ S') (f : M ⟶ N)
    (h : x ≫ f = k ≫ y) [HasPullback ((projection zero).app M) x]
    [HasPullback ((projection zero).app N) y] :
    fiberMap zero k f h ≫ fiberPath zero y = fiberPath zero x ≫ (ihom D).map f :=
  pullback.lift_fst _ _ _

/-- The base projection of the tangent fiber map is the original base followed by `k`. -/
@[reassoc (attr := simp)]
theorem fiberMap_base {S' N : C} {x : S ⟶ M} {y : S' ⟶ N} (k : S ⟶ S') (f : M ⟶ N)
    (h : x ≫ f = k ≫ y) [HasPullback ((projection zero).app M) x]
    [HasPullback ((projection zero).app N) y] :
    fiberMap zero k f h ≫ fiberBase zero y = fiberBase zero x ≫ k :=
  pullback.lift_snd _ _ _

/-- The identity square induces the identity on the chosen tangent fiber. -/
@[simp]
theorem fiberMap_id (x : S ⟶ M) [HasPullback ((projection zero).app M) x] :
    fiberMap zero (𝟙 S) (𝟙 M) (x := x) (y := x) (by simp) = 𝟙 (fiber zero x) := by
  apply pullback.hom_ext <;> simp

/-- The tangent fiber map of a composite square is the composite of the tangent fiber maps. -/
@[reassoc]
theorem fiberMap_comp {S' S'' N L : C} {x : S ⟶ M} {y : S' ⟶ N} {z : S'' ⟶ L}
    (k : S ⟶ S') (k' : S' ⟶ S'') (f : M ⟶ N) (f' : N ⟶ L)
    (h : x ≫ f = k ≫ y) (h' : y ≫ f' = k' ≫ z)
    [HasPullback ((projection zero).app M) x] [HasPullback ((projection zero).app N) y]
    [HasPullback ((projection zero).app L) z] :
    fiberMap zero k f h ≫ fiberMap zero k' f' h' =
      fiberMap zero (k ≫ k') (f ≫ f') (x := x) (y := z) (by
        rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) := by
  apply pullback.hom_ext <;> simp

/-- A morphism `P ⟶ fiber zero x` over `k : P ⟶ S` is equivalently an uncurried tangent
path `D ⊗ P ⟶ M` whose value at `zero` is `k ≫ x`. The inverse lifts the curried path and `k`
through the chosen pullback. The case `k = 𝟙 S` gives sections of the fiber family. -/
def fiberPathEquiv (x : S ⟶ M) [HasPullback ((projection zero).app M) x] {P : C} (k : P ⟶ S) :
    {q : P ⟶ fiber zero x // q ≫ fiberBase zero x = k} ≃
      {p : D ⊗ P ⟶ M // zeroAt zero P ≫ p = k ≫ x} :=
  (show _ ≃ {p : P ⟶ (ihom D).obj M // p ≫ (projection zero).app M = k ≫ x} from
    { toFun := fun q ↦ ⟨q.1 ≫ fiberPath zero x, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, q.2]⟩
      invFun := fun p ↦ ⟨pullback.lift p.1 k p.2, pullback.lift_snd _ _ _⟩
      left_inv := fun q ↦ Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans q.2.symm))
      right_inv := fun p ↦ Subtype.ext (pullback.lift_fst _ _ _) }).trans
    (pathEquiv zero (k ≫ x))

/-- The uncurried path of a lift into the tangent fiber is read off its path projection. -/
@[simp]
theorem fiberPathEquiv_apply (x : S ⟶ M) [HasPullback ((projection zero).app M) x]
    {P : C} (k : P ⟶ S) (q : {q : P ⟶ fiber zero x // q ≫ fiberBase zero x = k}) :
    (fiberPathEquiv zero x k q).1 = uncurry (q.1 ≫ fiberPath zero x) := rfl

/-- The lift of a based path has that path's curry as its path projection. -/
@[reassoc (attr := simp)]
theorem fiberPathEquiv_symm_path (x : S ⟶ M) [HasPullback ((projection zero).app M) x]
    {P : C} (k : P ⟶ S) (p : {p : D ⊗ P ⟶ M // zeroAt zero P ≫ p = k ≫ x}) :
    ((fiberPathEquiv zero x k).symm p).1 ≫ fiberPath zero x = curry p.1 :=
  pullback.lift_fst _ _ _

/-- The forward fiber-path correspondence commutes with reindexing along `l : P' ⟶ P`. -/
theorem fiberPathEquiv_reindex (x : S ⟶ M) [HasPullback ((projection zero).app M) x]
    {P P' : C} (k : P ⟶ S) (l : P' ⟶ P)
    (q : {q : P ⟶ fiber zero x // q ≫ fiberBase zero x = k}) :
    (fiberPathEquiv zero x (l ≫ k) ⟨l ≫ q.1, by simp [q.2]⟩).1 =
      D ◁ l ≫ (fiberPathEquiv zero x k q).1 := by
  simp only [fiberPathEquiv_apply, Category.assoc, uncurry_natural_left]

/-- The inverse correspondence commutes with reindexing the based path along `l : P' ⟶ P`. -/
theorem fiberPathEquiv_symm_reindex (x : S ⟶ M) [HasPullback ((projection zero).app M) x]
    {P P' : C} (k : P ⟶ S) (l : P' ⟶ P)
    (p : {p : D ⊗ P ⟶ M // zeroAt zero P ≫ p = k ≫ x}) :
    ((fiberPathEquiv zero x (l ≫ k)).symm ⟨D ◁ l ≫ p.1, by
      rw [← Category.assoc, zeroAt_natural, Category.assoc, p.2, Category.assoc]⟩).1 =
      l ≫ ((fiberPathEquiv zero x k).symm p).1 := by
  apply pullback.hom_ext
  · rw [fiberPathEquiv_symm_path]
    change curry (D ◁ l ≫ p.1) = (l ≫ ((fiberPathEquiv zero x k).symm p).1) ≫ fiberPath zero x
    rw [Category.assoc, fiberPathEquiv_symm_path, curry_natural_left]
  · exact ((fiberPathEquiv zero x (l ≫ k)).symm _).2.trans (by
      rw [Category.assoc, ((fiberPathEquiv zero x k).symm p).2])

end CategoryTheory.PointedTangent
