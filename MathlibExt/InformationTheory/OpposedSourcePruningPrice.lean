/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Opposed signed changes under shared deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The cheapest
shared pruning mask for opposing count changes is determined here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OpposedSourcePruningPrice

/-- **One deletion mask for two sources seeking opposite count changes.** Denote the
available helpful private counts by $a,b$ and the shared zero and one counts by $z,o$.
The private harmful deletions $c,d$ are nonnegative; no upper bound on them is needed
since optimal masks use none. The other four arguments are the private helpful counts
and shared zero/one counts deleted. All represent disjoint groups of atoms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan defines flat sources. The opposed-change pruning constraints
are defined here. -/
def valid (a b z o A B u v x y c d : ℤ) : Prop :=
  0≤u ∧ u≤a ∧ 0≤v ∧ v≤b ∧ 0≤x ∧ x≤z ∧ 0≤y ∧ y≤o ∧ 0≤c ∧ 0≤d ∧
    A≤u-c+x-y ∧ B≤v-d+y-x

/-- **Project zero to the feasible shared imbalance to find the unique optimal counts.**
Assume nonnegative capacities and requested gains. Deleting shared zeros raises both
signed one-minus-zero counts, while deleting shared ones lowers both. The first source
needs a rise and the second a fall. If the stated interval is nonempty, the cheapest
mask has no harmful private deletions, no compensating shared pair, and exactly the
four helpful counts specified below. Unique counts do not assert unique named atoms.
An empty interval rules out a feasible mask altogether.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers uniform sources on finite supports. The
feasibility interval and exact shared-deletion bill are proved here. -/
theorem optimum (a b z o A B : ℤ) (cap : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ z ∧ 0 ≤ o)
    (target : 0 ≤ A ∧ 0 ≤ B) :
    let L := max (-o) (A-a); let H := min z (b-B); let m := max L (min H 0)
    let U := max (A-m) 0; let V := max (B+m) 0; let X := max m 0; let Y := max (-m) 0
    let ok := valid a b z o A B
    ((∃ u v x y c d,ok u v x y c d) ↔ L≤H) ∧ (L≤H → ok U V X Y 0 0 ∧
      ∀ u v x y c d,ok u v x y c d → U+V+X+Y≤u+v+x+y+c+d ∧
        (U+V+X+Y=u+v+x+y+c+d ↔ u=U ∧ v=V ∧ x=X ∧ y=Y ∧ c=0 ∧ d=0)) := by
  intro L H m U V X Y ok
  have span u v x y c d (h : ok u v x y c d) : L≤x-y ∧ x-y≤H := by
    dsimp only [ok,valid] at h; dsimp only [L,H]; omega
  have ready (h : L≤H) : ok U V X Y 0 0 := by
    have inside : L≤m ∧ m≤H := by dsimp only [m]; omega
    dsimp only [ok,valid,U,V,X,Y]; dsimp only [L,H] at inside; omega
  constructor
  · exact ⟨fun ⟨u,v,x,y,c,d,h⟩ ↦ (span u v x y c d h).1.trans (span u v x y c d h).2,
      fun h ↦ ⟨_,_,_,_,0,0,ready h⟩⟩
  · intro h; refine ⟨ready h,?_⟩; intro u v x y c d good
    let k := x-y; let bill := fun t : ℤ ↦ max (A-t) 0+max (B+t) 0+max t 0+max (-t) 0
    have ik := span u v x y c d good
    have proj (K : ℤ) (ik : L≤K ∧ K≤H) : bill m≤bill K ∧ (bill m=bill K ↔ K=m) := by
      dsimp only [bill,m]; omega
    obtain ⟨pq,eq⟩ := proj k ik
    dsimp only [ok,valid] at good
    have base : bill k≤u+v+x+y+c+d := by dsimp only [bill,k]; omega
    change bill m≤_ ∧ (bill m=_ ↔ _)
    refine ⟨pq.trans base,⟨?_,?_⟩⟩
    · intro tight; have km := eq.mp (le_antisymm pq (base.trans_eq tight.symm))
      change x-y=m at km; rw [km] at ik
      dsimp only [bill] at tight; dsimp only [U,V,X,Y]; omega
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; dsimp only [bill,U,V,X,Y]; ring

end MathlibExt.InformationTheory.OpposedSourcePruningPrice
