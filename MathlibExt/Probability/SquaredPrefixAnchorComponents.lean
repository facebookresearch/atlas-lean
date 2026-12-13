/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Signed checks for squared binary prefix means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional decisions along prefixes, pp. 59–60. Vadhan follows conditional success
probabilities down a binary choice tree. Here signed centered means are read only through squares
and selected sign anchors.
-/

@[expose] public section
namespace MathlibExt.Probability.SquaredPrefixAnchorComponents

/-- **Link between two nonzero readings in one observed split.** A split $S(p,l,r)$
means that the centered value at $p$ is the average of those at $l$ and $r$.
Distinct named nodes may be used in more than one split. Siblings can be linked
even when the parent has zero reading, so deleting zero vertices from the ordinary
parent-child graph would not define the right components.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional decisions along prefixes, pp. 59–60. Vadhan describes choosing successive bits
by conditional averages. The graph for recovering their signs from squared observations is
defined here. -/
def link {I : Type*} (S : I → I → I → Prop) (x : I → ℝ) (i j : I) :=
  x i≠0 ∧ x j≠0 ∧ ∃ p l r,S p l r ∧ i∈[p,l,r] ∧ j∈[p,l,r]

private theorem localSigns (a b c A B C : ℝ) (e : 2 * a = b + c) (f : 2 * A = B + C)
    (u : A ^ 2 = a ^ 2) (v : B ^ 2 = b ^ 2) (w : C ^ 2 = c ^ 2) :
    (A=a ∧ B=b ∧ C=c) ∨ (A= -a ∧ B= -b ∧ C= -c) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with h|h <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with k|k <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with j|j <;> grind

/-- **Signed checks resolve the squared deck exactly when they meet every live component.**
For every consistent assignment the sign change between it and the reference is
constant along every chain of linked nonzero readings. Conversely every such
component may be reversed on its own. Consequently a set of signed checks
identifies all values exactly when each nonzero vertex connects to a checked
one. This includes cancellation at a fork and isolated nonzero observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional decisions along prefixes, pp. 59–60. Vadhan follows branch-conditional
averages. This necessary and sufficient signed-anchor criterion concerns a squared-mean deck, not
conditional variance or skew. -/
theorem anchors {I : Type*} (S : I → I → I → Prop) (x : I → ℝ) (A : Set I)
    (consistent : ∀ p l r, S p l r → 2 * x p = x l + x r) :
    let edge := link S x
    let fit := fun y : I → ℝ ↦ (∀ i,(y i)^2=(x i)^2) ∧ ∀ p l r,S p l r → 2*y p=y l+y r
    (∀ y,fit y ↔ ∃ neg : I → Prop,(∀ i j,edge i j → (neg i ↔ neg j)) ∧
      ∀ i,(neg i → y i= -x i) ∧ (¬neg i → y i=x i)) ∧
      ((∀ y,fit y → (∀ i∈A,y i=x i) → y=x) ↔
        ∀ i,x i≠0 → ∃ j∈A,Relation.EqvGen edge i j) := by
  classical
  intro edge fit; have fiber y : fit y ↔ ∃ neg : I → Prop,(∀ i j,edge i j → (neg i ↔ neg j)) ∧
      ∀ i,(neg i → y i= -x i) ∧ (¬neg i → y i=x i) := by
    constructor
    · rintro ⟨sq,avg⟩
      refine ⟨fun i ↦ y i≠x i,?_,fun i ↦ ⟨fun h ↦
        (sq_eq_sq_iff_eq_or_eq_neg.mp (sq i)).resolve_left h,not_ne_iff.mp⟩⟩
      rintro i j ⟨ni,nj,p,l,r,split,hi,hj⟩
      have e := localSigns _ _ _ _ _ _ (consistent _ _ _ split)
        (avg _ _ _ split) (sq p) (sq l) (sq r)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> grind
    · rintro ⟨neg,same,h⟩
      have val i : y i=if neg i then -x i else x i := by split <;> grind
      have sq i : (y i)^2=(x i)^2 := by rw [val]; split <;> ring
      refine ⟨sq,?_⟩; intro p l r act
      have all i j (hi : i∈[p,l,r]) (hj : j∈[p,l,r]) (ni : x i≠0) (nj : x j≠0) : neg i ↔ neg j :=
        same i j ⟨ni,nj,p,l,r,act,hi,hj⟩
      have e := consistent _ _ _ act
      have m := all p l (by simp) (by simp); have n := all p r (by simp) (by simp)
      have t := all l r (by simp) (by simp)
      rw [val p,val l,val r]; split_ifs <;> grind
  refine ⟨fiber,?_⟩; constructor
  · intro uniq i live; by_contra! missed
    let neg := fun j ↦ Relation.EqvGen edge i j
    let y := fun j ↦ if neg j then -x j else x j
    have eqn a b (h : edge a b) : neg a ↔ neg b :=
      ⟨fun t ↦ .trans _ _ _ t (.rel _ _ h),fun t ↦ .trans _ _ _ t (.symm _ _ (.rel _ _ h))⟩
    have f : fit y := (fiber y).mpr ⟨neg,eqn,fun j ↦ ⟨fun h ↦ ite_eq_left h,fun h ↦ ite_eq_right h⟩⟩
    have eq := congrFun (uniq y f (fun j hj ↦ ite_eq_right (missed j hj))) i
    have rr : neg i := .refl _; dsimp only [y] at eq; rw [ite_eq_left rr] at eq
    exact live (by linarith)
  · intro cover y good obs; obtain ⟨neg,same,v⟩ := (fiber y).mp good
    have prop {i j} (h : Relation.EqvGen edge i j) : neg i ↔ neg j := by
      induction h with
      | rel a b h => exact same _ _ h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ik => exact ih.trans ik
    funext i; by_cases z : x i=0
    · have sq := good.1 i; rw [z] at sq ⊢; nlinarith only [sq]
    · obtain ⟨j,aj,path⟩ := cover i z
      by_cases e : neg i
      · have nj : x j≠0 := by
          by_contra zero
          have stay {a b} (h : Relation.EqvGen edge a b) : x a=0 ↔ x b=0 := by
            induction h with
            | rel _ _ h => exact iff_of_false h.1 h.2.1
            | refl => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih ik => exact ih.trans ik
          exact z ((stay path).mpr zero)
        have bad := (v j).1 ((prop path).mp e); rw [obs j aj] at bad
        exact False.elim (nj (by linarith))
      · exact (v i).2 e

end MathlibExt.Probability.SquaredPrefixAnchorComponents
