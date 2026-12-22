/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Reversal loads in a three-frame anonymous head movie -/

@[expose] public section
namespace FleetTurn
open Finset

/-- **The right-departing population at a site determines its arrivals from the left next tick.**
Heads take exactly one step and the leftmost occupied cell is nonnegative. The
count at site zero in the new frame comes only from left departures at one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit tape motion. The frame transport equations are local. Defined here. -/
def transport (p q r : Nat → Nat) := (∀ i,r i≤p i) ∧ r 0=p 0 ∧
  q 0=p 1-r 1 ∧ ∀ i,q (i+1)=r i+(p (i+2)-r (i+2))

/-- **Three anonymous frames determine a parity interval of feasible reversal counts.**
Take any compatible direction counts for the two observed transitions. These
counts are forced by the three populations, even with collisions and with several
heads at the same address. At each middle cell record the number arriving from
the left and the number leaving right. The minimum number reversing there is the
absolute difference of these counts; the maximum subtracts the excess of either
orientation from the population. For the total over cells zero through $n-1$,
every second integer between the summed bounds is attainable simultaneously by
local continuation pairings, and nothing else is. Empty frames are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed head moves. The three-frame turn spectrum is local. Proved here. -/
theorem spectrum (n : Nat) (p q s r h : Nat → Nat)
    (first : transport p q r) (next : transport q s h) :
    let incoming := fun i => if i=0 then 0 else r (i-1)
    let A := fun i => incoming i
    let B := h
    let lo := fun i => A i+B i-2*min (A i) (B i)
    let hi := fun i => A i+B i-2*(A i+B i-q i)
    let allowed := fun i z => ∃ rr rl lr ll : Nat,rr+rl=A i ∧ rr+lr=B i ∧
      rr+rl+lr+ll=q i ∧ z=rl+lr
    ((∀ v,transport p q v → v=r) ∧ ∀ v,transport q s v → v=h) ∧
      ∀ T,(∃ z : Nat → Nat,(∀ i<n,allowed i (z i)) ∧ (∑ i ∈ range n,z i)=T) ↔
        (∑ i ∈ range n,lo i)≤T ∧ T≤(∑ i ∈ range n,hi i) ∧
          T%2=(∑ i ∈ range n,lo i)%2 := by
  intro incoming A B lo hi allowed
  have unique u v x y (a : transport u v x) (b : transport u v y) : x=y := by
    funext k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|k; · exact a.2.1.trans b.2.1.symm
      rcases k with _|k
      · change x 1=y 1; have e := a.2.2.1; have f := b.2.2.1
        have g := a.1 1; have h := b.1 1; omega
      · change x (k+2)=y (k+2); have e := a.2.2.2 k; have f := b.2.2.2 k
        have g := a.1 (k+2); have h := b.1 (k+2)
        have smaller := ih k (by omega); omega
  refine ⟨⟨fun _ z => unique _ _ _ _ z first,fun _ z => unique _ _ _ _ z next⟩,?_⟩
  have pa i : A i≤q i := by
    cases i with | zero => simp [A,incoming] | succ i => simp [A,incoming,first.2.2.2 i]
  have pb i : B i≤q i := next.1 _
  have cell i t : allowed i t ↔ lo i≤t ∧ t≤hi i ∧ t%2=lo i%2 := by
    have x:=pa i; have y:=pb i; dsimp [allowed,lo,hi]
    constructor
    · rintro ⟨rr,rl,lr,ll,a,b,c,d⟩; omega
    · rintro ⟨a,b,c⟩; let rr := (A i+B i-t)/2
      refine ⟨rr,A i-rr,B i-rr,q i-(A i+B i-rr),?_⟩; dsimp [rr]; omega
  have endpoints i : lo i≤hi i ∧ hi i%2=lo i%2 := by
    dsimp [lo,hi]; have := pa i; have := pb i; omega
  have same k : (∑ i ∈ range k,hi i)%2=(∑ i ∈ range k,lo i)%2 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sum_range_succ]; have := (endpoints k).2; omega
  intro T; generalize hn : n=k; clear hn
  induction k generalizing T with
  | zero => simp; omega
  | succ k ih =>
    simp only [sum_range_succ]; constructor
    · rintro ⟨z,ok,rfl⟩; have t := (ih _).1 ⟨z,fun i m => ok i (by omega),rfl⟩
      have u := (cell k _).1 (ok k (by omega)); omega
    · rintro ⟨lb,ub,par⟩; let L := ∑ i ∈ range k,lo i; let H := ∑ i ∈ range k,hi i
      have whole := same k
      have le : L≤H := sum_le_sum (fun i _ => (endpoints i).1)
      let v := max (lo k) (T-H); have vk : allowed k v := (cell k v).2 (by
        change H%2=L%2 at whole; change L+lo k≤T at lb; change T≤H+hi k at ub
        change T%2=(L+lo k)%2 at par; have := endpoints k; dsimp [v]; omega)
      obtain ⟨z,ok,tot⟩ := (ih (T-v)).2 (by
        change H%2=L%2 at whole; change L+lo k≤T at lb; change T≤H+hi k at ub
        change T%2=(L+lo k)%2 at par; have := endpoints k; dsimp [L,H,v] at *; omega)
      let zz := fun i => if i=k then v else z i
      refine ⟨zz,?_,?_⟩
      · intro i m; by_cases eq : i=k; · subst i; simpa [zz] using vk
        simpa [zz,eq] using ok i (by omega)
      · have z0 : (∑ i ∈ range k,zz i)=∑ i ∈ range k,z i :=
          sum_congr rfl (fun i m => by simp [zz,(mem_range.mp m).ne])
        rw [z0,tot]; simp [zz]; dsimp [v]; omega

end FleetTurn
