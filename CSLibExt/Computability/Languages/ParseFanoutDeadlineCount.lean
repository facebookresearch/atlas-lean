/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Propagation on an ordered full binary shape -/

@[expose] public section
namespace ParseFanout

/-- **A call plan chooses the first child at each fork, independently at distinct occurrences.**
False selects the left child first. A leaf has the single empty plan.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary trees. Defined here. -/
abbrev Plan {A : Type*} : FreeMagma A → Type
  | .of _ => Unit | .mul l r => Bool × Plan l × Plan r

/-- **Plans form a finite space of position-tagged choices.**
Even identical subtrees have separate call decisions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the two child positions. Defined here. -/
@[instance_reducible] def domain {A : Type*} : (t : FreeMagma A) → Fintype (Plan t)
  | .of _ => inferInstanceAs (Fintype Unit)
  | .mul l r => letI := domain l; letI := domain r
                inferInstanceAs (Fintype (Bool × Plan l × Plan r))

/-- **Completion waits for both child subtrees, which can transmit concurrently.**
The first and second child are informed one and two ticks after their parent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the shape; the clock is local. Defined here. -/
def finish {A : Type*} : (t : FreeMagma A) → Plan t → Nat
  | .of _,_ => 0
  | .mul l r,(b,x,y) => if b then max (2+finish l x) (1+finish r y)
    else max (1+finish l x) (2+finish r y)

/-- **The optimal time is the smaller of the two parallel completion times at the root.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the two child occurrences. Defined here. -/
def clock {A : Type*} : FreeMagma A → Nat
  | .of _ => 0
  | .mul l r => min (max (1+clock l) (2+clock r)) (max (2+clock l) (1+clock r))

/-- **The deadline inventory includes every plan that fits, not only locally optimal plans.**
For a fork with deadline below two no plan fits. Otherwise the two child deadlines
differ by one, and exchanging the caller order exchanges those deadlines.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse shapes. Defined here. -/
def ways {A : Type*} : FreeMagma A → Nat → Nat
  | .of _,_ => 1
  | .mul l r,b => if b < 2 then 0 else
      ways l (b-1)*ways r (b-2)+ways l (b-2)*ways r (b-1)

/-- **The optimal time is attained and deadline counts recover all optimal tagged orders.**
Once informed, every fork calls without idling on its next two ticks. A locally
slower child should go first if minimizing at that fork, with either order allowed
when the two child optima agree. At the optimal deadline, faster branches can have
slack; all choices finishing by that deadline are counted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered shape. The propagation law is local. Proved here. -/
theorem propagation {A : Type*} (t : FreeMagma A) :
    let _ := domain t
    IsLeast {k | ∃ p : Plan t,finish t p=k} (clock t) ∧
    (∀ b,({p : Plan t | finish t p ≤ b} : Finset _).card=ways t b) ∧
    (∀ b,0 < ways t b ↔ clock t ≤ b) ∧
    ∀ l r : FreeMagma A,t=.mul l r → (max (1+clock l) (2+clock r)=clock t ↔ clock r ≤ clock l) := by
  classical
  intro _
  let inst (s : FreeMagma A) := domain s
  have opt (s : FreeMagma A) : IsLeast {k | ∃ p : Plan s,finish s p=k} (clock s) := by
    induction s with
    | ih1 a => exact ⟨⟨(),rfl⟩,fun _ _ => Nat.zero_le _⟩
    | ih2 l r il ir =>
      obtain ⟨⟨x,hx⟩,lb⟩ := il; obtain ⟨⟨y,hy⟩,rb⟩ := ir; constructor
      · by_cases e : clock r ≤ clock l
        · exact ⟨(false,x,y),by simp [finish,clock,hx,hy]; omega⟩
        · exact ⟨(true,x,y),by simp [finish,clock,hx,hy]; omega⟩
      · rintro _ ⟨⟨b,u,v⟩,rfl⟩; have a := lb ⟨u,rfl⟩; have c := rb ⟨v,rfl⟩
        cases b <;> simp [finish,clock] <;> omega
  have num (s : FreeMagma A) (b : Nat) :
      ({p : Plan s | finish s p ≤ b} : Finset _).card=ways s b := by
    induction s generalizing b with
    | ih1 a => simp [ways,finish,Plan]
    | ih2 l r il ir =>
      change ({p : Plan (.mul l r) | finish (.mul l r) p ≤ b} : Finset _).card=ways (.mul l r) b
      let L (k : Nat) := (Finset.univ : Finset (Plan l)).filter (fun p => finish l p ≤ k)
      let R (k : Nat) := (Finset.univ : Finset (Plan r)).filter (fun p => finish r p ≤ k)
      by_cases young : b < 2
      · rw [ways,ite_eq_left young,Finset.card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨tag,x,y⟩ m; have h := (Finset.mem_filter.mp m).2
        cases tag <;> simp [finish] at h <;> omega
      · let P := (({false} : Finset Bool) ×ˢ (L (b-1) ×ˢ R (b-2))) ∪
              ({true} ×ˢ (L (b-2) ×ˢ R (b-1)))
        have eq : ({p : Plan (.mul l r) | finish (.mul l r) p ≤ b} : Finset _)=P := by
          ext ⟨v,x,y⟩; rw [Finset.mem_filter]; dsimp only [P]
          simp only [Finset.mem_union,Finset.mem_product,Finset.mem_singleton,L,R,
            Finset.mem_filter,Finset.mem_univ,true_and]
          change (if v then max (2+finish l x) (1+finish r y) else
            max (1+finish l x) (2+finish r y))≤b ↔ _
          cases v <;> simp <;> omega
        have dis : Disjoint (({false} : Finset Bool) ×ˢ (L (b-1) ×ˢ R (b-2)))
            ({true} ×ˢ (L (b-2) ×ˢ R (b-1))) := by simp [Finset.disjoint_left]
        rw [eq,Finset.card_union_of_disjoint dis]; simp [ways,young,L,R,il,ir]
  refine ⟨opt t,num t,?_,?_⟩
  · intro b; rw [←num,Finset.card_pos]; constructor
    · rintro ⟨p,m⟩; exact ((opt t).2 ⟨p,rfl⟩).trans (Finset.mem_filter.mp m).2
    · intro h; obtain ⟨p,e⟩ := (opt t).1; exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ h⟩⟩
  · rintro l r rfl; rw [clock]; omega

end ParseFanout
