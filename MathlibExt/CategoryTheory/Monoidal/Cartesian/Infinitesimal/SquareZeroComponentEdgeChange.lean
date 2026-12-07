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

/-!
# Enlarging the selected edges of a square-zero disk cover

Adding edges merges incident components. Forgetting edge agreements pulls the choices of
lifts back along the quotient maps between the component sets.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B T : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)
  [∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  {e₀ e₁ : K → K → Prop} (h : ∀ a b, e₀ a b → e₁ a b)
  (o₀ : ∀ a b, e₀ a b → HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (o₁ : ∀ a b, e₁ a b → HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (base : T ⟶ firstOrderInfinitesimals B)

local notation "D" => firstOrderInfinitesimals
local notation "leg[" fs "," S "]" => (fun i : S ↦ map (fs (Subtype.val i)))
local notation "W[" S "]" => widePullback (D B) (fun i : S ↦ D (R (Subtype.val i))) leg[f,S]
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" S "," V "]" => Set.inclusion (Set.inter_subset_left (s := S) (t := V))
local notation "right[" S "," V "]" => Set.inclusion (Set.inter_subset_right (s := S) (t := V))
local notation "Occ[" i "]" => {a : K // i ∈ blocks a}
local notation "cmp[" e "," i "]" =>
  Relation.EqvGen.setoid (fun a b : Occ[i] ↦ e (Subtype.val a) (Subtype.val b))
local notation "Lift[" i "]" => {x : T ⟶ D (R i) // x ≫ map (f i) = base}

/-- Inclusion of selected edges sends the incident component of a block to its component in
the enlarged graph, with both graphs restricted to blocks containing the same label. -/
@[expose] def diskWideIncidentComponentMap (i : I) :
    Quotient cmp[e₀,i] → Quotient cmp[e₁,i] :=
  Quotient.map id (Relation.EqvGen.mono (fun a b edge ↦ h a.val b.val edge))

include h in
/-- Forget the extra edge agreements without changing any prescribed block point or its base.
The retained edge equations are valid even if the two families of overlap limits are chosen
independently. -/
@[expose] def diskWideForgetEdgeAgreements (p : {p : (∀ a, T ⟶ W[blocks a]) //
    (∀ a, p a ≫ WidePullback.base leg[f,blocks a] = base) ∧
    ∀ a b (edge : e₁ a b),
      letI := o₁ a b edge
      p a ≫ res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      p b ≫ res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]]}) :
    {p : (∀ a, T ⟶ W[blocks a]) //
    (∀ a, p a ≫ WidePullback.base leg[f,blocks a] = base) ∧
    ∀ a b (edge : e₀ a b),
      letI := o₀ a b edge
      p a ≫ res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      p b ≫
        res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]]} := by
  refine ⟨p.val, p.property.1, fun a b edge ↦ ?_⟩
  let := o₀ a b edge
  apply WidePullback.hom_ext leg[f,(blocks a ∩ blocks b : Set I)]
  · intro i
    have upper : p.val a ≫ WidePullback.π leg[f,blocks a] (left[blocks a,blocks b] i) =
        p.val b ≫ WidePullback.π leg[f,blocks b] (right[blocks a,blocks b] i) := by
      let := o₁ a b (h a b edge)
      have eq := congrArg (fun q : T ⟶ W[(blocks a ∩ blocks b : Set I)] ↦
        q ≫ WidePullback.π leg[f,(blocks a ∩ blocks b : Set I)] i)
        (p.property.2 a b (h a b edge))
      simpa only [Category.assoc, WidePullback.lift_π] using eq
    simpa only [Category.assoc, WidePullback.lift_π] using upper
  · simp only [Category.assoc, WidePullback.lift_base, p.property.1]

/-- The original component-choice equivalences identify forgetting edge agreements with
precomposition along the incident-component maps. -/
theorem diskWideComponentChoices_forgetEdgeAgreements (p : {p : (∀ a, T ⟶ W[blocks a]) //
    (∀ a, p a ≫ WidePullback.base leg[f,blocks a] = base) ∧
    ∀ a b (edge : e₁ a b),
      letI := o₁ a b edge
      p a ≫ res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      p b ≫ res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]]})
    (i : I) (q : Quotient cmp[e₀,i]) :
    diskWideComponentChoicesEquiv f blocks e₀ o₀ base
      (diskWideForgetEdgeAgreements f blocks h o₀ o₁ base p) i q =
    diskWideComponentChoicesEquiv f blocks e₁ o₁ base p i
      (diskWideIncidentComponentMap blocks h i q) := by
  induction q using Quotient.inductionOn with
  | _ a => rfl

/-- A family for the smaller edge relation extends to the larger one exactly when its choices
are constant on the incident-component identifications created by the extra edges. -/
theorem diskWideForgetEdgeAgreements_image_iff (p : {p : (∀ a, T ⟶ W[blocks a]) //
    (∀ a, p a ≫ WidePullback.base leg[f,blocks a] = base) ∧
    ∀ a b (edge : e₀ a b),
      letI := o₀ a b edge
      p a ≫ res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      p b ≫ res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]]}) :
    (∃ q, diskWideForgetEdgeAgreements f blocks h o₀ o₁ base q = p) ↔
      ∀ i (c d : Quotient cmp[e₀,i]),
        diskWideIncidentComponentMap blocks h i c = diskWideIncidentComponentMap blocks h i d →
          diskWideComponentChoicesEquiv f blocks e₀ o₀ base p i c =
            diskWideComponentChoicesEquiv f blocks e₀ o₀ base p i d := by
  constructor
  · rintro ⟨q, rfl⟩ i c d eq
    simp only [diskWideComponentChoices_forgetEdgeAgreements, eq]
  · intro constant
    let a := diskWideComponentChoicesEquiv f blocks e₀ o₀ base
    let b := diskWideComponentChoicesEquiv f blocks e₁ o₁ base
    let c (i : I) : Quotient cmp[e₁,i] → Lift[i] :=
      Quotient.lift (fun x ↦ a p i (Quotient.mk _ x)) (fun _ _ eq ↦
        constant _ _ _ (Quotient.sound eq))
    refine ⟨b.symm c, a.injective ?_⟩
    funext i q
    have read :=
      diskWideComponentChoices_forgetEdgeAgreements f blocks h o₀ o₁ base (b.symm c) i q
    change _ = b (b.symm c) i (diskWideIncidentComponentMap blocks h i q) at read
    rw [b.apply_symm_apply] at read
    refine read.trans ?_
    induction q using Quotient.inductionOn with
    | _ x => rfl

end CategoryTheory.firstOrderInfinitesimals
