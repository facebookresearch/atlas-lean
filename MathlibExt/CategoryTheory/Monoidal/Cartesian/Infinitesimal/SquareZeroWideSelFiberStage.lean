/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionFiber

/-!
# Stage restriction of wide selection fibers of square-zero disks

The native fiber equivalence commutes in each direction with precomposition. Each omitted
factor is restricted over the base of the moved target, including when no factor is selected.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v i j

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {B : C} {R : I → C} {T U : C}
  (sel : J → I) (f : ∀ i, R i ⟶ B)
  [RingObj B] [∀ i, RingObj (R i)] [∀ i, IsRingHom (f i)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "arrows[" fs "]" => (fun i ↦ map (fs i))
local notation "selected[" s "," fs "]" => (fun j ↦ map (fs (s j)))

variable [HasDisk[B]] [∀ i, HasDisk[R i]]
  [HasWidePullback D[B] (fun i ↦ D[R i]) arrows[f]]
  [HasWidePullback D[B] (fun j ↦ D[R (sel j)]) selected[sel,f]]

local notation "Src" => widePullback D[B] (fun i ↦ D[R i]) arrows[f]
local notation "Tgt" => widePullback D[B] (fun j ↦ D[R (sel j)]) selected[sel,f]
local notation "select" =>
  WidePullback.lift (arrows := selected[sel,f]) (WidePullback.base arrows[f])
    (fun j ↦ WidePullback.π arrows[f] (sel j)) (fun j ↦ WidePullback.π_arrow arrows[f] (sel j))
local notation "Fiber[" p "]" => {x : _ ⟶ Src // x ≫ select = p}
local notation "e[" p "]" => diskWidePullbackSelectFiberEquiv sel f p

/-- Stage restriction on the actual selector fiber is precomposition by the stage morphism `g`,
so its new prescribed target is `g ≫ y`. -/
@[expose] def diskWidePullbackSelectFiberPrecomp (g : U ⟶ T) (y : T ⟶ Tgt) (z : Fiber[y]) :
    Fiber[g ≫ y] :=
  ⟨g ≫ z.val, by rw [Category.assoc, z.property]⟩

/-- Stage restriction of the dependent lifting data precomposes every omitted lift, now over the
base of `g ≫ y`. Transport along an equality of selected labels commutes with precomposition,
so the repeated-label condition holds for the restricted target. -/
@[expose] def diskWidePullbackSelectDataPrecomp (g : U ⟶ T) (y : T ⟶ Tgt)
    (z : {_rest : (∀ a : {i : I // ¬ ∃ j, sel j = i},
      {w : T ⟶ D[R a.val] // w ≫ map (f a.val) = y ≫ WidePullback.base selected[sel,f]}) //
      ∀ j k (h : sel j = sel k),
        cast (congrArg (fun i ↦ T ⟶ D[R i]) h) (y ≫ WidePullback.π selected[sel,f] j) =
          y ≫ WidePullback.π selected[sel,f] k}) :
    {_rest : (∀ a : {i : I // ¬ ∃ j, sel j = i},
      {w : U ⟶ D[R a.val] // w ≫ map (f a.val) = (g ≫ y) ≫ WidePullback.base selected[sel,f]}) //
      ∀ j k (h : sel j = sel k),
        cast (congrArg (fun i ↦ U ⟶ D[R i]) h) ((g ≫ y) ≫ WidePullback.π selected[sel,f] j) =
          (g ≫ y) ≫ WidePullback.π selected[sel,f] k} := by
  refine ⟨fun a ↦ ⟨g ≫ (z.val a).val, ?_⟩, ?_⟩
  · rw [Category.assoc, (z.val a).property, Category.assoc]
  · intro j k h
    have transport {a b : I} (h : a = b) (x : T ⟶ D[R a]) :
        cast (congrArg (fun i ↦ U ⟶ D[R i]) h) (g ≫ x) =
          g ≫ cast (congrArg (fun i ↦ T ⟶ D[R i]) h) x := by
      cases h
      rfl
    rw [Category.assoc, Category.assoc, transport h, z.property j k h]

/-- Reading the omitted projections of a restricted point gives the restriction of its original
omitted projections. The target of both paths uses the base of `g ≫ y`. -/
theorem diskWidePullbackSelectFiberEquiv_precomp (g : U ⟶ T) (y : T ⟶ Tgt) (z : Fiber[y]) :
    e[g ≫ y] (diskWidePullbackSelectFiberPrecomp sel f g y z) =
      diskWidePullbackSelectDataPrecomp sel f g y (e[y] z) := by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  exact Category.assoc g z.val (WidePullback.π arrows[f] a.val)

/-- The inverse wide lift at the restricted target agrees with restriction of the original
inverse lift, for every compatible family of omitted disks. -/
theorem diskWidePullbackSelectFiberEquiv_symm_precomp (g : U ⟶ T) (y : T ⟶ Tgt)
    (z : {_rest : (∀ a : {i : I // ¬ ∃ j, sel j = i},
      {w : T ⟶ D[R a.val] // w ≫ map (f a.val) = y ≫ WidePullback.base selected[sel,f]}) //
      ∀ j k (h : sel j = sel k),
        cast (congrArg (fun i ↦ T ⟶ D[R i]) h) (y ≫ WidePullback.π selected[sel,f] j) =
          y ≫ WidePullback.π selected[sel,f] k}) :
    e[g ≫ y].symm (diskWidePullbackSelectDataPrecomp sel f g y z) =
      diskWidePullbackSelectFiberPrecomp sel f g y (e[y].symm z) := by
  apply (e[g ≫ y]).injective
  rw [Equiv.apply_symm_apply, diskWidePullbackSelectFiberEquiv_precomp, Equiv.apply_symm_apply]

end CategoryTheory.firstOrderInfinitesimals
