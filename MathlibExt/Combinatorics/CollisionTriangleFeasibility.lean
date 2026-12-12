/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Collision feasibility for three keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.3, collision example, pp. 66–67. Vadhan defines pairwise
independent hash functions. This feasible region allows arbitrary joint hash laws and is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CollisionTriangleFeasibility
open Finset

/-- **Collision shape of three hash addresses.** Code zero means all keys agree;
one, two and three mean only the first-second, second-third and first-third pairs agree,
respectively. Code four means all addresses differ. These cases need no ordering on buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.3, collision example, pp. 66–67. Vadhan defines a joint
output law for hashing. This partition of three-key outcomes is specified here. -/
def shape {B : Type*} [DecidableEq B] (x y z : B) : Fin 5 :=
  if x=y then (if y=z then 0 else 1) else if y=z then 2 else if x=z then 3 else 4

/-- **Feasible triple collision rates.** Given pair collision masses $a,b,c$ and
triple mass $t$, the all-equal shape has mass $t$, each single-pair shape has its pair
mass minus $t$, and the no-collision shape has the remaining mass. A normalized nonnegative
shape law exists exactly when $t$ lies between the displayed endpoints. Three bucket names
suffice to realize all five shapes. With at most two buckets the no-collision mass must
vanish; all four other shapes remain realizable using two names.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.3, collision example, pp. 66–67. Vadhan compares pairwise
output probabilities. This feasible-region and support calculation for three keys under arbitrary
weighted hash tables is proved here. -/
theorem region (a b c t : ℝ) :
    let ok := fun p : Fin 5 → ℝ ↦ (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧ p 0=t ∧
      p 0+p 1=a ∧ p 0+p 2=b ∧ p 0+p 3=c
    let lower := max 0 ((a+b+c-1)/2); let upper := min a (min b c)
    (∀ p,ok p → p=![t,a-t,b-t,c-t,1-a-b-c+2*t]) ∧
      ((∃ p,ok p) ↔ lower ≤ t ∧ t ≤ upper) ∧
      ((∃ p,ok p ∧ p 4=0) ↔ lower ≤ t ∧ t ≤ upper ∧ a+b+c=1+2*t) ∧
      (∀ i : Fin 5,∃ x y z : Fin 3,shape x y z=i) ∧
      (∀ i : Fin 5,(∃ x y z : Bool,shape x y z=i) ↔ i ≠ 4) := by
  classical
  intro ok lower upper
  let tab : Fin 5 → ℝ := ![t,a-t,b-t,c-t,1-a-b-c+2*t]
  have unique p (h : ok p) : p=tab := by
    obtain ⟨_,norm,h0,h1,h2,h3⟩ := h; rw [Fin.sum_univ_five] at norm
    funext i; fin_cases i <;> simp [tab] <;> linarith
  have test : ok tab ↔ lower ≤ t ∧ t ≤ upper := by
    dsimp only [ok,lower,upper]; simp only [max_le_iff,le_min_iff]
    constructor
    · rintro ⟨pos,_,_,_,_,_⟩; have h0 := pos 0; have h1 := pos 1; have h2 := pos 2
      have h3 := pos 3; have h4 := pos 4; simp [tab] at h0 h1 h2 h3 h4; grind
    · rintro ⟨⟨z,l⟩,e,f,g⟩; refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [tab] <;> linarith
      · rw [Fin.sum_univ_five]; simp [tab]; ring
      all_goals simp [tab]
  refine ⟨unique,⟨fun ⟨p,h⟩ ↦ test.mp (unique p h ▸ h),fun h ↦ ⟨tab,test.mpr h⟩⟩,?_,?_,?_⟩
  · constructor
    · rintro ⟨p,h,empty⟩; obtain ⟨l,u⟩ := test.mp (unique p h ▸ h)
      rw [unique p h] at empty; simp [tab] at empty; exact ⟨l,u,by linarith⟩
    · rintro ⟨l,u,eq⟩; exact ⟨tab,test.mpr ⟨l,u⟩,by simp [tab]; linarith⟩
  · decide +kernel
  · decide +kernel

end MathlibExt.Combinatorics.CollisionTriangleFeasibility
