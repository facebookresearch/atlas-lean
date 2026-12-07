/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentChoices
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentChoices

/-! # Stage restriction of incident-component choices -/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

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
  (edges : K → K → Prop)
  (overlap : ∀ a b, edges a b → HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (base : T ⟶ firstOrderInfinitesimals B) (g : U ⟶ T)

local notation "D" => firstOrderInfinitesimals
local notation "leg[" S "]" => (fun i : S ↦ map (f (Subtype.val i)))
local notation "W[" S "]" => widePullback (D B) (fun i : S ↦ D (R (Subtype.val i))) leg[S]
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" S "," V "]" => Set.inclusion (Set.inter_subset_left (s := S) (t := V))
local notation "right[" S "," V "]" => Set.inclusion (Set.inter_subset_right (s := S) (t := V))
local notation "Occ[" i "]" => {a : K // i ∈ blocks a}
local notation "components[" i "]" =>
  Relation.EqvGen.setoid (fun a b : Occ[i] ↦ edges (Subtype.val a) (Subtype.val b))
/-- Both directions of the native incident-component equivalence commute with
precomposition. The base and block points are moved by the stage map, and each
choice is precomposed at the same incident component of the same label. -/
theorem diskWideComponentChoicesEquiv_precomp :
    let blockData (X : C) (b : X ⟶ D B) :=
      {p : (∀ a, X ⟶ W[blocks a]) //
        (∀ a, p a ≫ WidePullback.base leg[blocks a] = b) ∧
        ∀ a a' (e : edges a a'),
          letI := overlap a a' e
          p a ≫ res[leg[blocks a], leg[(blocks a ∩ blocks a' : Set I)], left[blocks a, blocks a']] =
          p a' ≫
            res[leg[blocks a'], leg[(blocks a ∩ blocks a' : Set I)], right[blocks a, blocks a']]}
    let choices (X : C) (b : X ⟶ D B) :=
      (∀ i : I, Quotient components[i] → {x : X ⟶ D (R i) // x ≫ map (f i) = b})
    let here := diskWideComponentChoicesEquiv f blocks edges overlap base
    let there := diskWideComponentChoicesEquiv f blocks edges overlap (g ≫ base)
    let onBlocks (p : blockData T base) : blockData U (g ≫ base) :=
      ⟨fun a ↦ g ≫ p.val a, fun a ↦ by rw [Category.assoc, p.property.1 a],
        fun a b e ↦ by
          have h := congrArg (fun m ↦ g ≫ m) (p.property.2 a b e)
          simpa only [Category.assoc] using h⟩
    let onChoices (c : choices T base) : choices U (g ≫ base) :=
      fun i q ↦ ⟨g ≫ (c i q).val, by rw [Category.assoc, (c i q).property]⟩
    (∀ p, there (onBlocks p) = onChoices (here p)) ∧
      (∀ c, there.symm (onChoices c) = onBlocks (here.symm c)) := by
  intro blockData choices here there onBlocks onChoices
  have forward (p : _) : there (onBlocks p) = onChoices (here p) := by
    funext i q
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Subtype.ext
      exact Category.assoc g (p.val a.val) (WidePullback.π leg[blocks a.val] ⟨i, a.property⟩)
  refine ⟨forward, fun c ↦ ?_⟩
  apply there.injective
  rw [Equiv.apply_symm_apply, forward, Equiv.apply_symm_apply]

end CategoryTheory.firstOrderInfinitesimals
