/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Binary bigram counts on an open word with fixed first letter -/

@[expose] public section
namespace BigramRun
open Finset

/-- **The profile records the number of switches and the stay counts at both bits.**
The start bit precedes the supplied suffix. The second coordinate counts equal pairs
at the starting bit; the third counts equal pairs at the opposite bit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words and adjacent positions. Defined here. -/
def profile (b : Bool) : List Bool → Nat × Nat × Nat
  | [] => (0,0,0)
  | c::v => let (k,x,y) := profile c v
            if b=c then (k,x+1,y) else (k+1,y,x)

/-- **The run counts track blocks at the start bit and at its opposite.**
One switch prepends a single run and reverses the roles of the two bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
consecutive letters. Defined here. -/
def runs : Nat → Nat × Nat
  | 0 => (1,0) | k+1 => ((runs k).2+1,(runs k).1)

/-- **The switch destination sequence alternates from the opposite of the initial bit.**
The actual final bit is the last switch destination, or the start if there is none.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. Defined here. -/
def skeleton (b : Bool) : Nat → List Bool
  | 0 => [] | k+1 => (!b)::skeleton (!b) k

/-- **The measured switch list retains the destination of every unequal adjacent pair.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
adjacent positions. Defined here. -/
def changes (b : Bool) : List Bool → List Bool
  | [] => [] | c::v => if b=c then changes c v else c::changes c v

private def words (b : Bool) : Nat → Nat → Nat → Finset (List Bool)
  | 0,x,y => if y=0 then {List.replicate x b} else ∅
  | k+1,0,y => (words (!b) k y 0).image ((!b)::·)
  | k+1,x+1,y => (words b (k+1) x y).image (b::·) ∪ (words (!b) k y (x+1)).image ((!b)::·)
termination_by k x y => k+x+y

/-- **A feasible switch skeleton gives one multichoose factor for each bit’s stay count.**
For $k$ switches, the list of switch destinations fixes both directed off-diagonal
bigram counts and the final bit. A proposed pair of off-diagonal counts whose sum is
$k$ must be the counts of that list. With $x,y$ stays at the two bits, the product
counts distinct suffixes, not just collections of unordered pairs. The first symbol
is fixed and is not repeated at the end to form a cyclic bigram.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite substrings. The exact type count is local. Proved here. -/
theorem fiber (b : Bool) (k x y : Nat) :
    (∀ c w,changes c w=skeleton c (profile c w).1) ∧
    ∃ W : Finset (List Bool),(∀ v,v ∈ W ↔ profile b v=(k,x,y)) ∧
      W.card=(runs k).1.multichoose x*(runs k).2.multichoose y := by
  have change' (c w) : changes c w=skeleton c (profile c w).1 := by
    induction w generalizing c with
    | nil => rfl
    | cons a w ih => by_cases eq : c=a
                     · subst c; simp [changes,profile,ih]
                     · have e : a=(!c) := by cases a <;> cases c <;> simp_all
                       subst a; simp [changes,profile,skeleton,ih]
  have step (a c w) : profile a (c::w)=
      if a=c then ((profile c w).1,(profile c w).2.1+1,(profile c w).2.2)
      else ((profile c w).1+1,(profile c w).2.2,(profile c w).2.1) := rfl
  have base (a x y) (v : List Bool) : profile a v=(0,x,y) ↔ y=0 ∧ v=List.replicate x a := by
    induction v generalizing a x y with
    | nil => cases x <;> cases y <;> simp [profile]
    | cons c v ih => rw [step]; split_ifs with e
                     · subst a; cases x with
                       | zero => simp
                       | succ x =>
                         simp only [Prod.mk.injEq,Nat.succ.injEq,List.replicate_succ,
                           List.cons.injEq,true_and]
                         have h := ih c x y; simp only [Prod.ext_iff] at h; tauto
                     · cases x <;> simp [Ne.symm e,List.replicate_succ]
  have ok (a k x y v) : v ∈ words a k x y ↔ profile a v=(k,x,y) := by
    induction a,k,x,y using words.induct generalizing v with
    | case1 a x => rw [words,base]; simp
    | case2 a x y no => rw [words,base]; simp [no]
    | case3 a k y ih =>
      rw [words]; cases v with
      | nil => simp [profile]
      | cons c v => cases c <;> cases a <;> simp_all [Prod.ext_iff] <;> tauto
    | case4 a k x y il ir =>
      rw [words]; cases v with
      | nil => simp [profile]
      | cons c v => cases c <;> cases a <;> simp_all [Prod.ext_iff] <;> tauto
  have count (a k x y) :
      (words a k x y).card=(runs k).1.multichoose x*(runs k).2.multichoose y := by
    induction a,k,x,y using words.induct with
    | case1 a x => simp [words,runs]
    | case2 a x y no => cases y <;> simp_all [words,runs]
    | case3 a k y ih => rw [words,card_image_of_injective _ List.cons_injective,ih,runs]; simp
    | case4 a k x y il ir =>
      rw [words,card_union_of_disjoint,card_image_of_injective _ List.cons_injective,
        card_image_of_injective _ List.cons_injective,il,ir,runs,Nat.multichoose_succ_succ]
      · ring
      · apply disjoint_left.mpr; intro w l r; obtain ⟨u,_,rfl⟩ := mem_image.mp l
        obtain ⟨v,_,e⟩ := mem_image.mp r; cases a <;> simp at e
  exact ⟨change',words b k x y,ok b k x y,count b k x y⟩

/-- **The edge ledger lists actual overlapping bigrams without closing the word into a cycle.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
adjacent letter positions. Defined here. -/
def edges (b : Bool) : List Bool → List (Bool × Bool)
  | [] => [] | c::w => (b,c)::edges c w

/-- **The product count applies to four specified bigram totals and a specified last bit.**
The proposed off-diagonal counts must equal those on the alternating switch list of
the prescribed total length. Its last bit with the start as default must also match.
Failure of either test gives no words. Diagonal counts then contribute the two
independent run-allocation factors, including when a bit never appears.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed substrings. The endpoint-sensitive count is local. Proved here. -/
theorem ledger (b last : Bool) (u d x y : Nat) :
    let k := u+d; let sk := skeleton b k
    let room := sk.count (!b)=u ∧ sk.count b=d ∧ sk.getLastD b=last
    ∃ W : Finset (List Bool),(∀ w,w ∈ W ↔ let E := edges b w;
      E.count (b,!b)=u ∧ E.count (!b,b)=d ∧ E.count (b,b)=x ∧ E.count (!b,!b)=y ∧
        w.getLastD b=last) ∧
      W.card=if room then (runs k).1.multichoose x*(runs k).2.multichoose y else 0 := by
  classical
  intro k sk room
  have info (a w) : let E := edges a w; let p := profile a w; let s := changes a w
      (∀ c,E.count (!c,c)=s.count c) ∧ E.count (a,a)=p.2.1 ∧ E.count (!a,!a)=p.2.2 ∧
        s.length=p.1 ∧ s.getLastD a=w.getLastD a := by
    induction w generalizing a with
    | nil => simp [edges,profile,changes]
    | cons c w ih =>
      obtain ⟨pass,e,f,g,h⟩ := ih c
      have t := pass true; have q := pass false
      cases a <;> cases c <;>
        simp_all [edges,profile,changes,List.count_cons] <;> grind
  have sum (z : List Bool) (a : Bool) : z.count (!a)+z.count a=z.length := by
    induction z with | nil => rfl | cons c z ih => cases c <;> cases a <;> simp_all <;> omega
  obtain ⟨alt,W,mem,size⟩ := fiber b k x y
  by_cases ok : room
  · refine ⟨W,?_,by simp [ok,size]⟩; intro w; rw [mem]; obtain ⟨p,h,l,n,fin⟩ := info b w
    constructor
    · intro e; have eq : changes b w=sk := by rw [alt b w,e]
      have a := p (!b); have c := p b; simp only [Bool.not_not] at a
      rw [eq] at a c fin; rw [e] at h l
      exact ⟨a.trans ok.1,c.trans ok.2.1,h,l,fin.symm.trans ok.2.2⟩
    · rintro ⟨a,c,h',l',_⟩; have t := p (!b); simp only [Bool.not_not] at t
      have pk : (profile b w).1=k := calc
        _ = (changes b w).length := n.symm
        _ = (changes b w).count (!b)+(changes b w).count b := (sum ..).symm
        _ = k := by rw [←t,←p b,a,c]
      exact Prod.ext pk (Prod.ext (h.symm.trans h') (l.symm.trans l'))
  · refine ⟨∅,?_,by simp [ok]⟩; intro w; simp only [notMem_empty,false_iff]; rintro ⟨a,c,_,_,finish⟩
    obtain ⟨p,_,_,n,fin⟩ := info b w; have t := p (!b); simp only [Bool.not_not] at t
    have pk : (profile b w).1=k := calc
      _ = (changes b w).length := n.symm
      _ = (changes b w).count (!b)+(changes b w).count b := (sum ..).symm
      _ = k := by rw [←t,←p b,a,c]
    have e : changes b w=sk := by rw [alt b w,pk]
    apply ok; unfold room; rw [←e]; exact ⟨t.symm.trans a,(p b).symm.trans c,fin.trans finish⟩

end BigramRun
