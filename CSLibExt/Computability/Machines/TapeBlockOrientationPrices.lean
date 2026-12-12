/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Independent orientation choices for a line of tape blocks -/

@[expose] public section
namespace TapeOrientation
open Finset

/-- **Reflection exchanges the two ends of a block and preserves all internal distances.**
Each site has a block and a base address. An orientation is a set of block indices.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape locations and head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape address model. Defined here. -/
def place {X : Type*} {m : Nat} (blk : X → Fin m) (lo hi : Fin m → Int) (a : X → Int)
    (S : Finset (Fin m)) (x : X) := if blk x ∈ S then lo (blk x)+hi (blk x)-a x else a x

/-- **The head travel bill counts the absolute length of each prescribed transition.**
Repeated transitions are charged once per occurrence. An empty demand list costs zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape locations and head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes unit moves of the head. Defined here. -/
def bill {X : Type*} (p : X → Int) (moves : List (X × X)) : Int :=
  (moves.map (fun e => |p e.2-p e.1|)).sum

/-- **The best tape orientations flip every negative-gain block and no positive-gain block.**
The blocks lie in order on disjoint intervals. Flipping one reflects all its sites in
that interval. For any prescribed transitions the signed cost changes add, with no
pair interaction. Consequently all optima are the required negative-gain flips plus
an arbitrary subset of the zero-gain flips. The count is a power of two, even with
no moves or with blocks none of whose sites are visited.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape locations and head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
head movement. The layout optimization is local. Proved here. -/
theorem optimize {X : Type*} {m : Nat} (blk : X → Fin m) (lo hi : Fin m → Int) (a : X → Int)
    (inside : ∀ x, lo (blk x) ≤ a x ∧ a x ≤ hi (blk x))
    (separate : ∀ i j, i < j → hi i ≤ lo j) (moves : List (X × X)) :
    let cost := fun S => bill (place blk lo hi a S) moves
    let d := fun i => cost {i}-cost ∅
    let neg := univ.filter (fun i => d i<0); let zero := univ.filter (fun i => d i=0)
    (∀ S,cost S=cost ∅+∑ i ∈ S,d i) ∧ IsLeast (univ.image cost : Set Int) (cost neg) ∧
      (∀ S,cost S=cost neg ↔ neg ⊆ S ∧ S ⊆ neg ∪ zero) ∧
      (univ.filter (fun S : Finset (Fin m) => cost S=cost neg)).card=2^zero.card := by
  classical
  intro cost d neg zero
  let addr := place blk lo hi a
  let shift (x : X) := lo (blk x)+hi (blk x)-2*a x
  have at' (S x) : addr S x=a x+(if blk x ∈ S then shift x else 0) := by
    dsimp [addr,place,shift]; split_ifs <;> ring
  have stays (S x) : lo (blk x)≤addr S x ∧ addr S x≤hi (blk x) := by
    have := inside x; dsimp [addr,place]; split_ifs <;> omega
  have left (S x y) (h : blk x<blk y) : addr S x≤addr S y :=
    (stays S x).2.trans ((separate _ _ h).trans (stays S y).1)
  let change (S : Finset (Fin m)) (v : X) := if blk v ∈ S then shift v else 0
  let toll (S : Finset (Fin m)) (x y : X) := if blk x<blk y then change S y-change S x else
    if blk y<blk x then change S x-change S y else 0
  have diff (S x y) : |addr S y-addr S x|=|a y-a x|+toll S x y := by
    rcases lt_trichotomy (blk x) (blk y) with lt|eq|gt
    · have z := left S _ _ lt; have z' := left ∅ _ _ lt; simp [addr,place] at z'
      rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),at',at']; simp [toll,lt,change]; ring
    · dsimp [addr,place,toll]; rw [eq]; simp only [lt_self_iff_false,ite_false,add_zero]
      split_ifs <;> try rfl
      rw [show lo (blk y)+hi (blk y)-a y-(lo (blk y)+hi (blk y)-a x)= -(a y-a x) by ring,abs_neg]
    · have z := left S _ _ gt; have z' := left ∅ _ _ gt; simp [addr,place] at z'
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega),at',at']
      simp [toll,gt,gt.not_gt,change]; ring
  have sumChange (S : Finset (Fin m)) (v) : (∑ i ∈ S,change {i} v)=change S v := by
    simp [change,sum_ite_eq]
  have sumToll (S : Finset (Fin m)) (x y) : (∑ i ∈ S,toll {i} x y)=toll S x y := by
    dsimp [toll]; split_ifs <;> simp [sum_sub_distrib,sumChange]
  have additive (es : List (X × X)) (S : Finset (Fin m)) : bill (addr S) es=bill a es+
      ∑ i ∈ S,(bill (addr {i}) es-bill a es) := by
    induction es with
    | nil => simp [bill]
    | cons e es ih =>
      have add (p) : bill p (e::es)=|p e.2-p e.1|+bill p es := rfl
      rw [add,add,ih,diff]; simp only [add,diff];
      simp_rw [show ∀ i,|a e.2-a e.1|+toll {i} e.1 e.2+bill (addr {i}) es-
          (|a e.2-a e.1|+bill a es)=toll {i} e.1 e.2+(bill (addr {i}) es-bill a es) by intro; ring]
      rw [sum_add_distrib,sumToll]; ring
  have empty : cost ∅=bill a moves := by
    have e : place blk lo hi a ∅=a := by funext x; simp [place]
    dsimp only [cost]; rw [e]
  have law (S) : cost S=cost ∅+∑ i ∈ S,d i := by simpa [d,empty] using additive moves S
  let entry (S : Finset (Fin m)) (i) := if i ∈ S then d i else 0
  have form (S) : cost S=cost ∅+∑ i,entry S i := by rw [law]; simp [entry,sum_ite_mem]
  have point (S i) : entry neg i≤entry S i := by simp [neg,entry]; split_ifs <;> omega
  have crit (S) : cost S=cost neg ↔ neg ⊆ S ∧ S ⊆ neg ∪ zero := by
    rw [form S,form neg,add_right_inj,eq_comm,sum_eq_sum_iff_of_le (fun i _ => point S i)]
    simp only [mem_univ,forall_const]; dsimp [entry,neg,zero]; constructor <;> intro h <;> grind
  have count : univ.filter (fun S : Finset (Fin m) => cost S=cost neg)=
      zero.powerset.image (neg ∪ ·) := by
    ext S; simp only [mem_filter,mem_univ,true_and,mem_image,mem_powerset,crit]; constructor
    · rintro ⟨n,s⟩; exact ⟨S \ neg,by grind,by grind⟩
    · rintro ⟨U,uz,rfl⟩; grind
  refine ⟨law,⟨mem_image_of_mem _ (mem_univ neg),?_⟩,crit,?_⟩
  · rintro z zm; obtain ⟨S,_,rfl⟩ := mem_image.mp zm; rw [form neg,form S]; gcongr; exact point ..
  · rw [count,card_image_of_injOn,card_powerset]; intro s sm t tm eq
    have a := mem_powerset.mp sm; have b := mem_powerset.mp tm
    have dis : Disjoint neg zero := by simp [neg,zero,disjoint_left]; omega
    ext i; have := congrArg (fun u : Finset (Fin m) => i ∈ u) eq; simp at this
    grind [disjoint_left]

end TapeOrientation
