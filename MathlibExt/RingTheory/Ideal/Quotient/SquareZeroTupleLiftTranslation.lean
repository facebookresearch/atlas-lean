/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroTupleLift
import Mathlib.Tactic.Ring

/-!
# Translation in a fiber of pairwise square-zero lifts

For a square-zero ideal and a fixed joint lift `b`, the other joint lifts are obtained by
adding directions from the additive kernel of the mixed-products map at `b`. The kernel
depends only on the quotient coordinates, and changing the base lift translates the direction
by the difference of the two base lifts.
-/

@[expose] public section

namespace Ideal.Quotient

variable {A ι : Type*} [CommRing A]

/-- The joint lifts of a fixed quotient tuple, with all pairwise products zero. -/
abbrev PairwiseSquareZeroLift (I : Ideal A) (x : ι → A ⧸ I) :=
  {b : ι → A // (∀ i, mk I (b i) = x i) ∧ ∀ i j, b i * b j = 0}

/-- The linear terms of all products at `b`, including the diagonal terms. -/
def pairwiseSquareZeroMixedMap (I : Ideal A) (b : ι → A) : (ι → I) →+ (ι × ι → A) where
  toFun t ij := b ij.1 * (t ij.2 : A) + b ij.2 * (t ij.1 : A)
  map_zero' := funext fun _ ↦ by simp
  map_add' s t := funext fun _ ↦ by
    simp only [Pi.add_apply, Submodule.coe_add, mul_add]
    abel

/-- Evaluation of the mixed-products map at a pair of labels. -/
@[simp]
theorem pairwiseSquareZeroMixedMap_apply (I : Ideal A) (b : ι → A) (t : ι → I) (i j : ι) :
    pairwiseSquareZeroMixedMap I b t (i, j) = b i * (t j : A) + b j * (t i : A) := rfl

/-- The additive subgroup of directions preserving all pairwise products to first order. -/
abbrev pairwiseSquareZeroDirections (I : Ideal A) (b : ι → A) : AddSubgroup (ι → I) :=
  (pairwiseSquareZeroMixedMap I b).ker

variable {I : Ideal A}

/-- Over a square-zero ideal, the mixed-products map is independent of the representatives. -/
theorem pairwiseSquareZeroMixedMap_eq (hI : I ^ 2 = ⊥) {b c : ι → A}
    (hbc : ∀ i, mk I (b i) = mk I (c i)) :
    pairwiseSquareZeroMixedMap I b = pairwiseSquareZeroMixedMap I c := by
  have product_eq (i : ι) (t : I) : b i * t = c i * t := by
    have hd : b i - c i ∈ I := eq_zero_iff_mem.mp (by rw [map_sub, hbc i, sub_self])
    have hm : (b i - c i) * (t : A) ∈ I * I := Ideal.mul_mem_mul hd t.property
    rw [← pow_two, hI, Ideal.mem_bot, sub_mul] at hm
    exact sub_eq_zero.mp hm
  ext t ij
  obtain ⟨i, j⟩ := ij
  simp only [pairwiseSquareZeroMixedMap_apply, product_eq]

variable (hI : I ^ 2 = ⊥) {x : ι → A ⧸ I}

include hI in
private theorem product_zero_of_direction {b : ι → A} (hb : ∀ i j, b i * b j = 0)
    (t : pairwiseSquareZeroDirections I b) :
    ∀ i j, (b i + (t.1 i : A)) * (b j + (t.1 j : A)) = 0 := by
  have ht : pairwiseSquareZeroMixedMap I b t.1 = 0 := t.property
  have hc := (pairwise_sq_zero_correction_iff hI b (-t.1)).mpr (fun i j ↦ by
    have hij := congrFun ht (i, j)
    simp only [pairwiseSquareZeroMixedMap_apply, Pi.zero_apply] at hij
    rw [hb i j, Pi.neg_apply, Pi.neg_apply, Submodule.coe_neg, Submodule.coe_neg, mul_neg,
      mul_neg, ← neg_add, hij, neg_zero])
  simpa only [Pi.neg_apply, Submodule.coe_neg, sub_neg_eq_add] using hc

/-- The native kernel parametrizes all joint lifts, by addition to the chosen lift. -/
@[no_expose]
def pairwiseSquareZeroLiftTranslation (b : PairwiseSquareZeroLift I x) :
    pairwiseSquareZeroDirections I b.1 ≃ PairwiseSquareZeroLift I x where
  toFun t := ⟨fun i ↦ b.1 i + (t.1 i : A),
    fun i ↦ by rw [map_add, eq_zero_iff_mem.mpr (t.1 i).property, add_zero, b.property.1 i],
    product_zero_of_direction hI b.property.2 t⟩
  invFun c := by
    let d (i : ι) : I := ⟨c.1 i - b.1 i, eq_zero_iff_mem.mp (by
      rw [map_sub, c.property.1 i, b.property.1 i, sub_self])⟩
    refine ⟨d, ?_⟩
    change pairwiseSquareZeroMixedMap I b.1 d = 0
    have hc := (pairwise_sq_zero_correction_iff hI b.1 (-d)).mp (fun i j ↦ by
      change (b.1 i - -(c.1 i - b.1 i)) * (b.1 j - -(c.1 j - b.1 j)) = 0
      rw [show b.1 i - -(c.1 i - b.1 i) = c.1 i by abel,
        show b.1 j - -(c.1 j - b.1 j) = c.1 j by abel]
      exact c.property.2 i j)
    funext ⟨i, j⟩
    have hij := hc i j
    rw [b.property.2 i j, Pi.neg_apply, Pi.neg_apply, Submodule.coe_neg, Submodule.coe_neg,
      mul_neg, mul_neg, ← neg_add] at hij
    exact (neg_eq_zero.mp hij.symm)
  left_inv t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact add_sub_cancel_left _ _
  right_inv c := by
    apply Subtype.ext
    funext i
    change b.1 i + (c.1 i - b.1 i) = c.1 i
    abel

/-- The forward coordinate is literal addition. -/
@[simp]
theorem pairwiseSquareZeroLiftTranslation_apply (b : PairwiseSquareZeroLift I x)
    (t : pairwiseSquareZeroDirections I b.1) (i : ι) :
    (pairwiseSquareZeroLiftTranslation hI b t).1 i = b.1 i + (t.1 i : A) := by
  unfold pairwiseSquareZeroLiftTranslation
  rfl

/-- The inverse coordinate is the literal difference from the base lift. -/
@[simp]
theorem pairwiseSquareZeroLiftTranslation_symm_apply (b c : PairwiseSquareZeroLift I x) (i : ι) :
    ((pairwiseSquareZeroLiftTranslation hI b).symm c).1 i = c.1 i - b.1 i := by
  unfold pairwiseSquareZeroLiftTranslation
  rfl

/-- Changing the base from `b` to `c` subtracts the direction from `b` to `c`. -/
theorem pairwiseSquareZeroLiftTranslation_change_base (b c a : PairwiseSquareZeroLift I x) :
    ((pairwiseSquareZeroLiftTranslation hI c).symm a).1 =
      ((pairwiseSquareZeroLiftTranslation hI b).symm a).1 -
        ((pairwiseSquareZeroLiftTranslation hI b).symm c).1 := by
  funext i
  apply Subtype.ext
  simp only [Pi.sub_apply, Submodule.coe_sub, pairwiseSquareZeroLiftTranslation_symm_apply]
  abel

end Ideal.Quotient
