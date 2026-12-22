/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Substitution distance to balanced parentheses of the same length -/

@[expose] public section
namespace BracketFlip

/-- **The summary counts unmatched closes followed by unmatched opens after cancellation.**
True denotes an opening parenthesis. The first component counts closes that have no
opening partner to their left; the second counts openings remaining at the end.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced parentheses and unambiguous grammar, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
the balanced-parenthesis language. Defined here. -/
def debt : List Bool → Nat × Nat
  | [] => (0,0)
  | false::s => ((debt s).1+1,(debt s).2)
  | true::s => ((debt s).1-1,(debt s).2+if (debt s).1=0 then 1 else 0)

/-- **A stack scan fails on an unmatched close and otherwise returns its final height.**
A balanced word takes height zero back to zero without failure.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced parentheses and unambiguous grammar, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
balanced-parenthesis language. Defined here. -/
def scan : Nat → List Bool → Option Nat
  | h,[] => some h | h,true::s => scan (h+1) s
  | 0,false::_ => none | h+1,false::s => scan h s

/-- **The substitution bill counts unequal symbols on the two aligned lists.**
The repair theorem applies this count only to words of the same length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced parentheses and unambiguous grammar, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words of parentheses. Defined here. -/
def flips : List Bool → List Bool → Nat
  | a::s,b::t => (if a=b then 0 else 1)+flips s t | _,_ => 0

/-- **The minimum fixed-length repair bill is the sum of the two rounded-up half debts.**
If $c$ closes and $o$ opens remain unmatched, an even-length word requires exactly
$\lceil c/2\rceil+\lceil o/2\rceil$ flips. Odd-length inputs have no balanced repair
using only substitutions. The empty word needs none.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced parentheses and unambiguous grammar, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the balanced words. Proved here. -/
theorem repair (w : List Bool) : let c := (debt w).1; let o := (debt w).2
    ((∃ y : List Bool,y.length=w.length ∧ scan 0 y=some 0) ↔ w.length%2=0) ∧
    (w.length%2=0 → IsLeast {k | ∃ y : List Bool,y.length=w.length ∧ scan 0 y=some 0 ∧ flips w y=k}
      ((c+1)/2+(o+1)/2)) := by
  intro c o
  have read (s : List Bool) (h : Nat) : scan h s=
      if (debt s).1≤h then some (h-(debt s).1+(debt s).2) else none := by
    induction s generalizing h with
    | nil => simp [scan,debt]
    | cons a s ih =>
      cases a with
      | false => cases h <;> simp [scan,debt,ih]
      | true => cases z : (debt s).1 <;>
          simp [scan,debt,ih,z,Nat.add_comm,Nat.add_left_comm]
  have balanced (s : List Bool) : scan 0 s=some 0 ↔ (debt s).1=0 ∧ (debt s).2=0 := by
    rw [read]; split_ifs <;> simp_all
  have parity (s : List Bool) : s.length%2=((debt s).1+(debt s).2)%2 := by
    induction s with
    | nil => rfl
    | cons a s ih => cases a <;> simp only [List.length_cons,debt] <;> (try split_ifs) <;> omega
  have lower (s t : List Bool) (len : s.length=t.length) : ∃ u d : Nat,flips s t=u+d ∧
      (debt s).1≤(debt t).1+2*u ∧ (debt s).2+(debt t).1+2*u=(debt s).1+(debt t).2+2*d := by
    induction s generalizing t with
    | nil => cases t with
      | nil => exact ⟨0,0,rfl,le_rfl,rfl⟩
      | cons => simp at len
    | cons a s ih => cases t with
      | nil => simp at len
      | cons b t =>
        obtain ⟨u,d,bill,cap,eq⟩ := ih t (by simpa using len)
        cases a <;> cases b
        · refine ⟨u,d,?_,?_,?_⟩ <;> simp [debt,flips,bill] <;> omega
        · refine ⟨u+1,d,?_,?_,?_⟩ <;> by_cases ct : (debt t).1=0 <;>
            simp [debt,flips,bill,ct] <;> omega
        · refine ⟨u,d+1,?_,?_,?_⟩ <;> by_cases cs : (debt s).1=0 <;>
            simp [debt,flips,bill,cs] <;> omega
        · refine ⟨u,d,?_,?_,?_⟩ <;> by_cases ct : (debt t).1=0 <;>
            by_cases cs : (debt s).1=0 <;> simp [debt,flips,bill,cs,ct] <;> omega
  have append (p q s t : List Bool) (h : p.length=q.length) :
      flips (p++s) (q++t)=flips p q+flips s t := by
    induction p generalizing q with
    | nil => cases q <;> simp_all [flips]
    | cons a p ih => cases q with
      | nil => simp at h
      | cons b q => simp [flips,ih q (by simpa using h),Nat.add_assoc]
  have block (a : Bool) (v : List Bool) : flips (List.replicate v.length a) v=v.count (!a) := by
    induction v with
    | nil => rfl
    | cons b v ih => cases a <;> cases b <;> simp [List.replicate_succ,flips,ih,Nat.add_comm]
  have pad (p s : List Bool) : debt (p++true::false::s)=debt (p++s) := by
    induction p with
    | nil => simp [debt]
    | cons a p ih => cases a <;> simp [debt,ih]
  have forms (v : List Bool) : (∃ p s,v=p++true::false::s) ∨
      ∃ c o,v=List.replicate c false++List.replicate o true := by
    induction v with
    | nil => exact Or.inr ⟨0,0,rfl⟩
    | cons a v ih => rcases ih with ⟨p,s,rfl⟩|⟨c,o,rfl⟩
                     · exact Or.inl ⟨a::p,s,rfl⟩
                     · cases a
                       · exact Or.inr ⟨c+1,o,by simp [List.replicate_succ]⟩
                       · cases c with
                         | zero => exact Or.inr ⟨0,o+1,by simp [List.replicate_succ]⟩
                         | succ c => exact Or.inl ⟨[],List.replicate c false++List.replicate o true,
                              by simp [List.replicate_succ]⟩
  have close (n : Nat) (v : List Bool) :
      debt (List.replicate n false++v)=((debt v).1+n,(debt v).2) := by
    induction n with | zero => simp | succ n ih => simp [List.replicate_succ,debt,ih,Nat.add_assoc]
  have opens (n : Nat) (v : List Bool) : debt (List.replicate n true++v)=
      ((debt v).1-n,(debt v).2+(n-(debt v).1)) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,debt,ih]; split_ifs <;> omega
  have attain (v : List Bool) (even : v.length%2=0) : ∃ y : List Bool,y.length=v.length ∧
      debt y=(0,0) ∧ flips v y=((debt v).1+1)/2+((debt v).2+1)/2 := by
    generalize m : v.length=n at *; induction n using Nat.strong_induction_on generalizing v with
    | ind n ih => rcases forms v with ⟨p,s,rfl⟩|⟨a,b,rfl⟩
                  · have len := m; simp only [List.length_append,List.length_cons] at len
                    obtain ⟨z,zl,ok,cost⟩ := ih (p++s).length (by simp; omega) (p++s)
                      rfl (by simp; omega)
                    let l := z.take p.length; let r := z.drop p.length
                    have split : l++r=z := List.take_append_drop ..
                    have ls : p.length=l.length := by simp [l,zl]
                    refine ⟨l++true::false::r,?_,by rw [pad,split,ok],?_⟩
                    · have := congrArg List.length split; simp at *; omega
                    · rw [append p l _ _ ls,pad,←cost,←split,append p l _ _ ls]; simp [flips]
                  · let U := List.replicate ((a+1)/2) true++List.replicate (a/2) false
                    let V := List.replicate (b/2) true++List.replicate ((b+1)/2) false
                    have lu : U.length=a := by simp [U]; omega
                    have lv : V.length=b := by simp [V]; omega
                    have repF (k) : debt (List.replicate k false)=(k,0) := by
                      simpa [debt] using close k []
                    have repT (k) : debt (List.replicate k true)=(0,k) := by
                      simpa [debt] using opens k []
                    simp only [List.length_append,List.length_replicate] at m
                    refine ⟨U++V,by simp [lu,lv,m],?_,?_⟩
                    · simp only [U,V,List.append_assoc,opens,close,repF]; congr 1 <;> omega
                    · rw [append _ _ _ _ (by simp [lu]),←lu,block,lu,←lv,block,lv,close,repT]
                      simp [U,V,List.count_replicate]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨v,len,ok⟩; have := parity v; obtain ⟨a,b⟩ := (balanced v).1 ok; omega
  · intro even; obtain ⟨v,len,ok,_⟩ := attain w even; exact ⟨v,len,(balanced v).2 (by simp [ok])⟩
  · intro even; obtain ⟨v,len,ok,cost⟩ := attain w even
    refine ⟨⟨v,len,(balanced v).2 (by simp [ok]),cost⟩,?_⟩; rintro _ ⟨t,tl,tb,rfl⟩
    obtain ⟨u,d,eq,a,b⟩ := lower w t tl.symm
    obtain ⟨ct,ot⟩ := (balanced t).1 tb; dsimp [c,o]; omega

end BracketFlip
