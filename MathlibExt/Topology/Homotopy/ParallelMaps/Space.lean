/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-!
# The cylinder with both ends attached to a target

Use the target points and the open cylinder as normal forms, with the final topology from
the target and the closed cylinder. No injectivity of the attaching maps is assumed.
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))
abbrev J := Ioo (0 : I) 1

inductive Space (f g : C(X, Y)) where
  | base (y : Y)
  | middle (z : J × X)

def cylinderFn (z : I × X) : Space f g :=
  if h : z.1 = 0 then .base (f z.2) else if k : z.1 = 1 then .base (g z.2) else
    .middle (⟨z.1, lt_of_le_of_ne (bot_le : (0:I) ≤ z.1) (Ne.symm h),
      lt_of_le_of_ne (le_top : z.1 ≤ (1:I)) k⟩, z.2)

abbrev Raw (X Y : Type u) := Y ⊕ (I × X)
def attach : Raw X Y → Space f g := Sum.elim Space.base (cylinderFn f g)
instance spaceTopology : TopologicalSpace (Space f g) := .coinduced (attach f g) inferInstance

@[simp] lemma start (x : X) : cylinderFn f g (0,x) = .base (f x) := by simp [cylinderFn]
@[simp] lemma finish (x : X) : cylinderFn f g (1,x) = .base (g x) := by simp [cylinderFn]
@[simp] lemma interiorPt (z : J × X) : cylinderFn f g (z.1.val,z.2) = .middle z := by
  obtain ⟨⟨t,lo,hi⟩,x⟩ := z; simp [cylinderFn, lo.ne', hi.ne]

/-- **Quotient presentation of the homotopy coequalizer.** For two continuous maps from
$X$ to $Y$, glue the two ends of the closed cylinder on $X$ to $Y$ by the first and the
second map in that order. The map from the disjoint union is a quotient map. The remaining
points of the cylinder are represented uniquely by an interior parameter and a point of $X$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151. -/
theorem quotient : IsQuotientMap (attach f g) where
  eq_coinduced := rfl
  surjective z := by cases z with
    | base y => exact ⟨.inl y,rfl⟩
    | middle q => exact ⟨.inr (q.1.val,q.2), interiorPt ..⟩

def incl : C(Y,Space f g) := ⟨_, (quotient f g).continuous.comp continuous_inl⟩
def tube : C(I × X,Space f g) := ⟨_, (quotient f g).continuous.comp continuous_inr⟩
def inside : C(J × X,Space f g) := ⟨Space.middle, by
  have h : Continuous (fun q : J × X => tube f g (q.1.val,q.2)) :=
    (tube f g).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact h.congr (interiorPt f g)⟩

lemma base_closed : IsClosedEmbedding (incl f g) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (incl f g).continuous
    (fun _ _ h => Space.base.inj h)
  intro s hs; rw [← (quotient f g).isClosed_preimage, isClosed_sum_iff]
  constructor
  · change IsClosed ((Space.base (f := f) (g := g)) ⁻¹' (Space.base '' s))
    rwa [preimage_image_eq _ (fun _ _ e => Space.base.inj e)]
  · have he : Sum.inr ⁻¹' (attach f g ⁻¹' ((incl f g) '' s)) =
        ({0} ×ˢ (f ⁻¹' s)) ∪ ({1} ×ˢ (g ⁻¹' s)) := by
      ext ⟨t,x⟩; by_cases a : t = 0 <;> by_cases b : t = 1 <;>
        simp [attach, incl, cylinderFn, a, b, Set.mem_prod, Set.mem_image] at *
    rw [he]; exact (isClosed_singleton.prod (hs.preimage f.continuous)).union
      (isClosed_singleton.prod (hs.preimage g.continuous))

lemma inside_open : IsOpenEmbedding (inside f g) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (inside f g).continuous
    (fun _ _ h => Space.middle.inj h)
  intro s hs; rw [← (quotient f g).isOpen_preimage, isOpen_sum_iff]
  constructor
  · have he : Sum.inl ⁻¹' (attach f g ⁻¹' (inside f g '' s)) = ∅ := by ext y; simp [attach,inside]
    rw [he]; exact isOpen_empty
  · let j : J × X → I × X := Prod.map Subtype.val id
    have he : Sum.inr ⁻¹' (attach f g ⁻¹' (inside f g '' s)) = j '' s := by
      ext z; constructor
      · rintro ⟨q,hq,h⟩
        change Space.middle q = cylinderFn f g z at h
        unfold cylinderFn at h; split at h <;> try contradiction
        split at h <;> try contradiction
        cases h; exact ⟨_,hq,rfl⟩
      · rintro ⟨q,hq,rfl⟩; exact ⟨q,hq,(interiorPt f g q).symm⟩
    rw [he]; exact (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap .id).isOpenMap s hs

variable {W : Type*} [TopologicalSpace W]
lemma continuous_iff (k : Space f g → W) : Continuous k ↔
    Continuous (k ∘ incl f g) ∧ Continuous (k ∘ tube f g) :=
  (quotient f g).continuous_iff.trans continuous_sum_dom

end HomotopyCoequalizer
