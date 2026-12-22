/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Locating two reversed pairs on a tape by positional moments -/

@[expose] public section
namespace PairMoment
open Finset

/-- **Sum the given powers of addresses occupied by marks on a paired tape.**
A pair with index $i$ marks cell $2i$ unless that pair was reversed, in which case
it marks cell $2i+1$. The starting orientation is known at every pair.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed tape cells. The checksum convention is local. Defined here. -/
def score (n : Nat) (reversed : Finset Nat) (k : Nat) : ℤ :=
  ∑ i ∈ range n,(2*(i:ℤ)+if i ∈ reversed then 1 else 0)^k

/-- **Quadratic checksums leave a bounded interval of aliases; a cubic sum locates both faults.**
Exactly two different pairs reverse. If the
quadratic total rises by $4s+2$, the candidate pairs are counted with both indices
on the finite tape and written in increasing order. This includes impossible
readings and sums near either tape end. The cubic total separates all candidates
in any one quadratic fiber; there is no need to read individual cells.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape positions. The paired-fault census and localization are local. Proved here. -/
theorem identify (n s : Nat) :
    let Q := fun a b k => score n {a,b} k-score n ∅ k
    (∀ a b c d,a < b → b < n → c < d → d < n →
      (Q a b 2=Q c d 2 ∧ Q a b 3=Q c d 3 ↔ a=c ∧ b=d)) ∧
      ∃ F : Finset (Nat × Nat),(∀ p,p ∈ F ↔ p.1 < p.2 ∧ p.2 < n ∧ Q p.1 p.2 2=4*(s:ℤ)+2) ∧
        F.card=(s+1)/2-(s+1-n) := by
  classical
  intro Q
  let bump := fun (i k : Nat) => (2*(i:ℤ)+1)^k-(2*(i:ℤ))^k
  have calcQ a b (ab : a < b) (bn : b < n) k : Q a b k=bump a k+bump b k := by
    dsimp only [Q,score]; rw [←sum_sub_distrib]
    have each (i : Nat) : (2*(i:ℤ)+if i ∈ ({a,b} : Finset Nat) then 1 else 0)^k-
        (2*(i:ℤ)+if i ∈ (∅ : Finset Nat) then 1 else 0)^k=
        (if i=a then bump a k else 0)+(if i=b then bump b k else 0) := by
      by_cases ia : i=a <;> by_cases ib : i=b <;> simp_all [bump]
    simp_rw [each]; rw [sum_add_distrib]; simp [bn,show a < n by omega]
  have square a b (ab : a < b) (bn : b < n) : Q a b 2=4*((a:ℤ)+b)+2 := by
    rw [calcQ _ _ ab bn]; dsimp [bump]; ring
  constructor
  · intro a b c d ab bn cd dn; constructor
    · rintro ⟨same,t⟩; rw [square _ _ ab bn,square _ _ cd dn] at same
      rw [calcQ _ _ ab bn,calcQ _ _ cd dn] at t; dsimp [bump] at t
      have sum : (b:ℤ)=c+d-a := by omega
      rw [sum] at t; have e : ((a:ℤ)-c)*(a-d)=0 := by nlinarith [t]
      rcases mul_eq_zero.mp e with h|h <;> omega
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · let J := Ico (s+1-n) ((s+1)/2); let lift := fun i => (i,s-i)
    refine ⟨J.image lift,?_,?_⟩
    · rintro ⟨a,b⟩; constructor
      · intro h; obtain ⟨i,m,eq⟩ := mem_image.mp h; obtain ⟨lo,hi⟩ := mem_Ico.mp m
        change (i,s-i)=(a,b) at eq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have ab : i < s-i := by omega
        have bn : s-i < n := by omega
        exact ⟨ab,bn,by rw [square _ _ ab bn]; omega⟩
      · rintro ⟨ab,bn,q⟩; rw [square _ _ ab bn] at q
        exact mem_image.mpr ⟨a,mem_Ico.mpr ⟨by omega,by omega⟩,
          Prod.ext rfl (by dsimp [lift]; omega)⟩
    · rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Nat.card_Ico]

end PairMoment
