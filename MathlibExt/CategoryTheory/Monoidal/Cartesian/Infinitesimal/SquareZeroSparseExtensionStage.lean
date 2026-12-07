/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSparseExtension
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSparseExtension

/-! # Stage restriction of the extension fibers of incomplete square-zero disk covers -/

public noncomputable section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B T U : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)
  [∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  [HasWidePullback (firstOrderInfinitesimals B)
    (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]
  (points : ∀ a, T ⟶ widePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val)))
  (base : T ⟶ firstOrderInfinitesimals B)
  (overBase : ∀ a, points a ≫ WidePullback.base (fun i : blocks a ↦ map (f i.val)) = base)
  (edges : K → K → Prop)
  (overlap : ∀ a b, edges a b →
    HasWidePullback (firstOrderInfinitesimals B)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
      (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (connected : ∀ i : I, ∀ a b : {a : K // i ∈ blocks a},
    Relation.EqvGen (fun a b : {a : K // i ∈ blocks a} ↦ edges a.val b.val) a b)

local notation "D" => firstOrderInfinitesimals
local notation "full" => (fun i : I ↦ map (f i))
local notation "leg[" fs "," S "]" => (fun i : S ↦ map (fs (Subtype.val i)))
local notation "WL" => widePullback (D B) (fun i : I ↦ D (R i)) full
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" S "," V "]" => Set.inclusion (Set.inter_subset_left (s := S) (t := V))
local notation "right[" S "," V "]" => Set.inclusion (Set.inter_subset_right (s := S) (t := V))
local notation "select[" S "]" => res[full,leg[f,S],(Subtype.val : S → I)]
local notation "Omitted" => {i : I // ¬ ∃ a, i ∈ blocks a}

variable (agree : ∀ a b (e : edges a b),
    letI := overlap a b e
    points a ≫
      res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      points b ≫
        res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]])
  (g : U ⟶ T)

/-- Both maps of the native extension-fiber equivalence commute with precomposition by `g`.
The prescribed base and block points are moved along `g`, their selected-edge agreements
are precomposed, and each omitted disk choice lies over the moved base. -/
theorem diskWideSparseExtensionFiberEquiv_precomp :
    let here := diskWideSparseExtensionFiberEquiv f blocks points base overBase
      edges overlap connected agree
    let there := diskWideSparseExtensionFiberEquiv f blocks (fun a ↦ g ≫ points a) (g ≫ base)
      (fun a ↦ by rw [Category.assoc, overBase a]) edges overlap connected
      (fun a b e ↦ by rw [Category.assoc, Category.assoc, agree a b e])
    let onExtensions
        (x : {x : T ⟶ WL // x ≫ WidePullback.base full = base ∧
          ∀ a, x ≫ select[blocks a] = points a}) :
        {x : U ⟶ WL // x ≫ WidePullback.base full = g ≫ base ∧
          ∀ a, x ≫ select[blocks a] = g ≫ points a} :=
      ⟨g ≫ x.val, by rw [Category.assoc, x.property.1],
        fun a ↦ by rw [Category.assoc, x.property.2 a]⟩
    let onChoices (c : ∀ i : Omitted, {y : T ⟶ D (R i.val) // y ≫ map (f i.val) = base}) :
        ∀ i : Omitted, {y : U ⟶ D (R i.val) // y ≫ map (f i.val) = g ≫ base} :=
      fun i ↦ ⟨g ≫ (c i).val, by rw [Category.assoc, (c i).property]⟩
    (∀ x, there (onExtensions x) = onChoices (here x)) ∧
      (∀ c, there.symm (onChoices c) = onExtensions (here.symm c)) := by
  intro here there onExtensions onChoices
  have forward (x : _) : there (onExtensions x) = onChoices (here x) := by
    funext i
    apply Subtype.ext
    exact Category.assoc g x.val (WidePullback.π full i.val)
  refine ⟨forward, fun c ↦ ?_⟩
  apply there.injective
  rw [Equiv.apply_symm_apply, forward, Equiv.apply_symm_apply]

end CategoryTheory.firstOrderInfinitesimals
