/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Joint output quotas on intersecting flat sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan studies
deterministic processing of flat sources. The two-support quota feasibility interval and
construction with abstention are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OverlappingSourceOutputQuotas
open Finset

/-- **An integral allocation of emissions across two exclusive regions and one shared region.**
Each integer slot is a distinct atom of the flat source. Allocate counts of each named
output independently in the three disjoint regions. Unused slots abstain. The two
quota vectors count all emitted labels on their respective supports, and $s$ is the
total number of shared slots used. This count model has no divisibility assumptions:
slots in each region can be numbered and assigned by label in blocks of these sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan uses uniform
laws on finite supports. This allocation form of a common decoder with abstention is defined
here. -/
def fits {I : Type*} [Fintype I] (x y : I → ℕ) (a b c s : ℕ) :=
  ∃ u v w : I → ℕ,(∀ i,x i=u i+w i ∧ y i=v i+w i) ∧
    (∑ i,u i)≤a ∧ (∑ i,v i)≤b ∧ (∑ i,w i)=s ∧ s≤c

private theorem fill {I : Type*} (S : Finset I) (cap : I → ℕ) (s : ℕ)
    (room : s ≤ ∑ i ∈ S, cap i) : ∃ w : I → ℕ,(∀ i,w i≤cap i) ∧ ∑ i∈S,w i=s := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => exact ⟨fun _ ↦ 0,fun _ ↦ Nat.zero_le _,by simp at room; simp [room]⟩
  | @insert i S fresh ih =>
    rw [sum_insert fresh] at room; let k := min s (cap i)
    obtain ⟨w,le,sz⟩ := ih (s-k) (by dsimp [k]; omega)
    refine ⟨Function.update w i k,?_,?_⟩
    · intro j; by_cases h : j=i
      · subst j; simpa only [Function.update_self] using (show k ≤ cap i from min_le_right ..)
      simpa [Function.update_of_ne h] using le j
    · rw [sum_insert fresh,Function.update_self]
      have eq : (∑ j∈S,Function.update w i k j)=∑ j∈S,w j := by
        apply sum_congr rfl; intro j hj; have ne : j≠i := fun h ↦ fresh (h ▸ hj)
        exact Function.update_of_ne ne k w
      rw [eq,sz]; dsimp [k]; omega

/-- **Every shared-emission total between the capacity bounds is achievable.**
Let $a,b$ count the exclusive slots of the two supports and $c$ their intersection.
For given nonnegative integer label quotas $x,y$, a common decoder emits on exactly
$s$ shared slots if and only if the two total demands do not exceed $a+s,b+s$, and
$s$ is bounded both by $c$ and by the sum of the per-label minima. There are no missing
integers inside this interval. In particular the formula tests any proposed pair of
flat-source uniform output quotas by taking the entries constant on labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers
flat-source extraction. The simultaneous quota interval and construction for two overlapping
supports with abstention are proved here. -/
theorem interval {I : Type*} [Fintype I] (x y : I → ℕ) (a b c s : ℕ) :
    fits x y a b c s ↔ (∑ i,x i)≤a+s ∧ (∑ i,y i)≤b+s ∧ s≤c ∧ s≤∑ i,min (x i) (y i) := by
  constructor
  · rintro ⟨u,v,w,eq,ua,vb,ws,sc⟩
    have X := sum_congr (s₁ := univ) rfl (fun i _ ↦ (eq i).1)
    have Y := sum_congr (s₁ := univ) rfl (fun i _ ↦ (eq i).2)
    rw [sum_add_distrib,ws] at X Y
    refine ⟨X.trans_le (Nat.add_le_add_right ua s),Y.trans_le (Nat.add_le_add_right vb s),sc,?_⟩
    rw [← ws]; apply sum_le_sum; intro i _
    obtain ⟨h,k⟩ := eq i; omega
  · rintro ⟨hx,hy,sc,room⟩
    obtain ⟨w,cap,sz⟩ := fill univ (fun i ↦ min (x i) (y i)) s room
    have left i : w i≤x i := (cap i).trans (min_le_left ..)
    have right i : w i≤y i := (cap i).trans (min_le_right ..)
    refine ⟨fun i ↦ x i-w i,fun i ↦ y i-w i,w,fun i ↦ ⟨(Nat.sub_add_cancel (left i)).symm,
      (Nat.sub_add_cancel (right i)).symm⟩,?_,?_,sz,sc⟩
    · rw [sum_tsub_distrib _ (fun i _ ↦ left i),sz]; omega
    · rw [sum_tsub_distrib _ (fun i _ ↦ right i),sz]; omega

end MathlibExt.InformationTheory.OverlappingSourceOutputQuotas
