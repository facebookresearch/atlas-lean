/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Leaf selections retaining named original parse forks -/

@[expose] public section
namespace ForkDemand
open Finset

/-- **The flag on an original fork asks whether both child sides must survive.**
Marks refer to occurrences in this ordered tree, not labels in a compressed output.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered forks. Marking these occurrences is local. Defined here. -/
inductive Tree where | tip | fork (marked : Bool) (l r : Tree)

/-- **A mask chooses or discards each original leaf.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
terminal occurrences. The selector representation is local. Defined here. -/
inductive Mask where | tip (selected : Bool) | fork (l r : Mask)
  deriving DecidableEq

/-- **A chosen leaf makes its subtree active.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary subtrees. The activity reading is local. Defined here. -/
def active : Mask → Bool | .tip a => a | .fork l r => active l || active r

/-- **A fitting mask has the original shape and exactly the requested branching occurrences.**
A unary surviving fork is suppressed and does not count as a branchpoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary parses. This occurrence test is local. Defined here. -/
def Fits : Tree → Mask → Prop
  | .tip,.tip _ => True
  | .fork b l r,.fork x y => Fits l x ∧ Fits r y ∧ b=(active x && active y)
  | _,_ => False

/-- **A subtree has a demand if some original fork in it is marked.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tree occurrences. The demand flag is local. Defined here. -/
def has : Tree → Bool | .tip => false | .fork b l r => b || has l || has r
/-- **The number of leaves counts possible singleton selections.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
terminal occurrences. This count is local. Defined here. -/
def leaves : Tree → Nat | .tip => 1 | .fork _ l r => leaves l+leaves r
private def blank : Tree → Mask | .tip => .tip false | .fork _ l r => .fork (blank l) (blank r)

/-- **The free frontier lists the sizes of independent one-leaf choices or detects a conflict.**
A demand-free active subtree supplies one freely chosen terminal. A marked fork
requires both sides. An unmarked fork with demands below both sides is impossible;
if only one side has demands then only that side remains active.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary shapes. The frontier reduction is local. Defined here. -/
def frontier : Tree → Option (List Nat)
  | .tip => some [1]
  | .fork true l r => do return (←frontier l)++(←frontier r)
  | .fork false l r => if has l then (if has r then none else frontier l)
    else if has r then frontier r else some [leaves l+leaves r]

private def pool : Tree → Finset Mask
  | .tip => {.tip true}
  | .fork true l r => ((pool l) ×ˢ (pool r)).image (fun p => .fork p.1 p.2)
  | .fork false l r => (if has r then ∅ else (pool l).image (fun x => .fork x (blank r))) ∪
      (if has l then ∅ else (pool r).image (fun y => .fork (blank l) y))

/-- **The product of the free frontier sizes counts all nonempty fitting leaf selections.**
A conflicting frontier gives zero, while every feasible list accounts for concrete
choices at the original positions, including different masks that produce equal
unlabeled output trees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. The exact fiber product is local. Proved here. -/
theorem census (t : Tree) : ∃ S : Finset Mask,(∀ x,x ∈ S ↔ Fits t x ∧ active x=true) ∧
    S.card=(frontier t).elim 0 List.prod := by
  have zero (w : Tree) : active (blank w)=false := by induction w <;> simp_all [blank,active]
  have off (w : Tree) (m : Mask) : Fits w m ∧ active m=false ↔ has w=false ∧ m=blank w := by
    induction w generalizing m with
    | tip => cases m with
      | tip a => cases a <;> simp [Fits,active,has,blank]
      | fork x y => simp [Fits,blank]
    | fork b l r il ir => cases m with
      | tip a => simp [Fits,blank]
      | fork x y => cases b <;> cases ax : active x <;> cases ay : active y <;>
          simp_all [Fits,active,has,blank] <;> grind
  have mem (w : Tree) (m : Mask) : m ∈ pool w ↔ Fits w m ∧ active m=true := by
    induction w generalizing m with
    | tip => cases m with
      | tip a => cases a <;> simp [Fits,active,pool]
      | fork x y => simp [pool,Fits]
    | fork b l r il ir => cases b with
      | true => cases m with
        | tip a => simp [pool,Fits]
        | fork x y => simp [pool,Fits,active,il,ir]; tauto
      | false =>
        cases m with
        | tip a => cases l' : has l <;> cases r' : has r <;> simp [pool,l',r',Fits]
        | fork x y =>
          have hx := off l x; have hy := off r y
          cases lx : has l <;> cases ry : has r <;> cases ax : active x <;> cases ay : active y <;>
            simp_all [pool,Fits,active] <;> grind
  have noMarks (w : Tree) (h : has w=false) : frontier w=some [leaves w] := by
    cases w with
    | tip => rfl
    | fork b l r => cases b <;> simp_all [has,frontier,leaves]
  refine ⟨pool t,mem t,?_⟩
  induction t with
  | tip => rfl
  | fork b l r il ir => cases b with
    | true =>
      rw [pool,card_image_of_injective _ (by rintro ⟨a,b⟩ ⟨c,d⟩ eq; cases eq; rfl),
        card_product,il,ir]
      cases fl : frontier l <;> cases fr : frontier r <;> simp [frontier,fl,fr,List.prod_append]
    | false =>
      have dis : Disjoint ((pool l).image (fun x => Mask.fork x (blank r)))
          ((pool r).image (fun y => Mask.fork (blank l) y)) := by
        apply disjoint_left.mpr; rintro m h k; obtain ⟨x,xm,rfl⟩ := mem_image.mp h
        obtain ⟨y,ym,e⟩ := mem_image.mp k; have eq := (Mask.fork.inj e).1
        have on := ((mem l x).1 xm).2; rw [←eq,zero] at on; cases on
      have li := card_image_of_injective (pool l) (f:=fun x => Mask.fork x (blank r))
        (fun _ _ e => (Mask.fork.inj e).1)
      have ri := card_image_of_injective (pool r) (f:=fun y => Mask.fork (blank l) y)
        (fun _ _ e => (Mask.fork.inj e).2)
      cases x : has l <;> cases y : has r <;>
        simp [pool,frontier,x,y,card_union_of_disjoint dis,li,ri,il,ir,noMarks] at *

end ForkDemand
