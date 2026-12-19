/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Optimal adjacent-pair query inventories on a cycle -/

@[expose] public section
namespace ArcStock
open Finset

/-- **A site is determined by the two adjacent pair probes containing it.**
The first and second coordinates index the two alternating probe banks. Each
has odd size. At site `(i,i)` both indices agree; the next site is `(i+1,i)`.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies membership queries.
The cyclic layout is local. Defined here. -/
def site {n : Nat} (p : ZMod n × ZMod n) := p.1=p.2 ∨ p.1=p.2+1

/-- **Repeated probe answers differ precisely on the bank indices belonging to one site alone.**
The two bank inventories give numbers of repetitions, not probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text gives bit queries. The
repeated-response distance is local. Defined here. -/
def distance {I : Type*} [DecidableEq I] (a b : I → Nat) (p q : I × I) :=
  (if p.1=q.1 then 0 else a p.1+a q.1)+(if p.2=q.2 then 0 else b p.2+b q.2)

/-- **An optimal bank alternates its two loads except at one overloaded adjacent pair.**
The phase names the second member of that pair. The integer e is the lie budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies input queries. The
bank pattern is local. Defined here. -/
def bank (m e : Nat) (s i : ZMod (2 * m + 1)) := e+if (i-s).val%2=0 then 1 else 0

private theorem pair (m e : Nat) (pos : 0 < m) (s i : ZMod (2 * m + 1)) :
    bank m e s i+bank m e s (i+1)=2*e+1+(if i+1=s then 1 else 0) := by
  let : Fact (1 < 2*m+1) := ⟨by omega⟩
  have z:=ZMod.val_lt (i-s); have val := ZMod.val_add (i-s) 1
  rw [ZMod.val_one] at val; have sh : i+1-s=(i-s)+1 := by abel
  have test : i+1=s ↔ ((i-s)+1).val=0 := by rw [←sh,ZMod.val_eq_zero,sub_eq_zero]
  simp only [bank,sh,test,val]; by_cases lt : (i-s).val+1<2*m+1
  · rw [Nat.mod_eq_of_lt lt]
    have parity (v : Nat) : (v+1)%2=1-v%2 := by
      rw [Nat.add_mod]; have h:=Nat.mod_lt v (by decide : 0<2)
      interval_cases v%2 <;> decide
    have rem : (i-s).val%2=0 ∨ (i-s).val%2=1 := by omega
    rcases rem with h|h <;> simp [parity,h] <;> omega
  · have eq : (i-s).val+1=2*m+1 := by omega
    rw [eq,Nat.mod_self]; split_ifs <;> omega

private theorem shift {n : Nat} [NeZero n] (f : ZMod n → Nat) :
    (∑ i,f (i+1))=∑ i,f i := Equiv.sum_comp (Equiv.addRight (1:ZMod n)) f

private theorem oneExtra {n : Nat} [NeZero n] (s : ZMod n) :
    (∑ i : ZMod n,if i+1=s then 1 else 0)=1 := by
  simp_rw [show ∀ i : ZMod n,i+1=s ↔ i=s-1 from fun _ => eq_sub_iff_add_eq.symm]; simp

private theorem budget (m e : Nat) (pos : 0 < m) (s : ZMod (2 * m + 1)) :
    (∑ i,bank m e s i)=(2*m+1)*e+m+1 := by
  have h:=sum_congr (s₁:=(univ : Finset (ZMod (2*m+1)))) rfl (fun i _ => pair m e pos s i)
  rw [sum_add_distrib,sum_add_distrib,shift,oneExtra] at h
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h; nlinarith only [h]

private theorem oddRigid (m : Nat) (u v : ZMod (2 * m + 1) → Nat)
    (pairEq : ∀ i, u i + u (i + 1) = v i + v (i + 1)) : u = v := by
  funext i; let d:=fun j => (u j:ℤ)-v j
  have turn j : d (j+1) = -d j := by dsimp [d]; have h:=pairEq j; omega
  have even (k : Nat) : d (i+((2*k:Nat):ZMod (2*m+1)))=d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq : i+((2*(k+1):Nat):ZMod (2*m+1))=(i+((2*k:Nat):ZMod (2*m+1))+1)+1 := by
        push_cast; ring
      rw [eq,turn,turn,neg_neg,ih]
  have odd :=turn (i+((2*m:Nat):ZMod (2*m+1))); rw [even] at odd
  have eq : i+((2*m:Nat):ZMod (2*m+1))+1=i := by
    rw [add_assoc,←Nat.cast_succ,ZMod.natCast_self,add_zero]
  rw [eq] at odd; dsimp [d] at odd; omega

private theorem cheapest (m e : Nat) (pos : 0 < m) (f : ZMod (2 * m + 1) → Nat)
    (adj : ∀ i, 2 * e + 1 ≤ f i + f (i + 1)) :
    (2*m+1)*e+m+1≤∑ i,f i ∧
      ((∑ i,f i)=(2*m+1)*e+m+1 → ∃ s, f=bank m e s) := by
  let slack:=fun i => f i+f (i+1)-(2*e+1)
  have split i : f i+f (i+1)=(2*e+1)+slack i := by dsimp [slack]; have :=adj i; omega
  have h:=sum_congr (s₁:=(univ : Finset (ZMod (2*m+1)))) rfl (fun i _ => split i)
  rw [sum_add_distrib,sum_add_distrib,shift] at h
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  constructor
  · have eq : (2*m+1)*(2*e+1)=2*((2*m+1)*e+m)+1 := by ring
    change (∑ i,f i)+(∑ i,f i)=(2*m+1)*(2*e+1)+(∑ i,slack i) at h
    rw [eq] at h; omega
  · intro bound; rw [bound] at h
    have unit : (∑ i,slack i)=1 := by nlinarith only [h]
    obtain ⟨x,_,xp⟩:=sum_pos_iff.mp (show 0<∑ i,slack i by omega)
    have rest:=sum_erase_add univ slack (mem_univ x); rw [unit] at rest
    have ex : slack x=1 := by omega
    have other i (ne : i≠x) : slack i=0 := by
      have le:=single_le_sum (f:=slack) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ i⟩)
      omega
    refine ⟨x+1,oddRigid m _ _ ?_⟩; intro i; rw [pair m e pos,split]
    by_cases eq : i=x
    · simp [eq,ex]
    · simp [eq,other i eq]

/-- **Two independent rotation phases describe every cheapest lie-resistant pair audit.**
There are four times m plus two sites, with m positive. The lie budget e is
positive. A schedule must separate different sites by more than twice e in its
bit responses. Its least number of probes is twice the displayed single-bank
budget. At that expense each alternating bank has one phase; any combination
of the phases works, including for sites that share neither incident probe.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies bit queries.
The complete optimal inventory is local. Proved here. -/
theorem optimal (m e : Nat) (many : 0 < m) (lies : 0 < e) (a b : ZMod (2 * m + 1) → Nat) :
    let safe := ∀ p q, site p → site q → p≠q → 2*e+1 ≤ distance a b p q
    let total := (∑ i,a i)+(∑ i,b i)
    let half := (2*m+1)*e+m+1
    (safe → 2*half ≤ total) ∧
      ((safe ∧ total = 2*half) ↔ ∃ s t, a=bank m e s ∧ b=bank m e t) := by
  intro safe total half
  let : Fact (1 < 2*m+1) := ⟨by omega⟩
  have sep (i : ZMod (2*m+1)) : i≠i+1 := by
    intro eq; have one : (1:ZMod (2*m+1))=0 := by
      simpa using add_left_cancel (eq.symm.trans (add_zero i).symm)
    exact one_ne_zero one
  have lower (h : safe) : (∀ i,2*e+1≤a i+a (i+1)) ∧ (∀ i,2*e+1≤b i+b (i+1)) := by
    constructor <;> intro i
    · have k:=h (i,i) (i+1,i) (Or.inl rfl) (Or.inr rfl) (by simp [sep i])
      simpa [distance,sep i] using k
    · have k:=h (i+1,i) (i+1,i+1) (Or.inr rfl) (Or.inl rfl) (by simp [sep i])
      simpa [distance,sep i] using k
  have overall (h : safe) := And.intro (cheapest m e many a (lower h).1)
    (cheapest m e many b (lower h).2)
  constructor
  · intro h; obtain ⟨l,r⟩:=overall h; dsimp [half,total]; omega
  · constructor
    · rintro ⟨h,bill⟩; obtain ⟨⟨l,L⟩,⟨r,R⟩⟩:=overall h; dsimp [half,total] at bill
      obtain ⟨s,hs⟩:=L (by omega); obtain ⟨t,ht⟩:=R (by omega); exact ⟨s,t,hs,ht⟩
    · rintro ⟨s,t,rfl,rfl⟩; constructor
      · rintro ⟨i,j⟩ ⟨k,l⟩ p q ne
        have aa u : 2*e+1≤bank m e s u+bank m e s (u+1) := by rw [pair m e many]; omega
        have bb u : 2*e+1≤bank m e t u+bank m e t (u+1) := by rw [pair m e many]; omega
        have floor z i : e≤bank m e z i := by dsimp [bank]; omega
        change i=j ∨ i=j+1 at p; change k=l ∨ k=l+1 at q
        dsimp only [distance]; by_cases ik : i=k <;> by_cases jl : j=l
        · exact False.elim (ne (Prod.ext ik jl))
        · simp only [ik,jl,ite_true,ite_false,zero_add]
          rcases p with p|p <;> rcases q with q|q <;> grind
        · simp only [ik,jl,ite_true,ite_false,add_zero]
          rcases p with p|p <;> rcases q with q|q <;> grind
        · simp only [ik,jl,ite_false]
          have :=floor s i; have :=floor s k; have :=floor t j; have :=floor t l; omega
      · dsimp [total,half]; rw [budget m e many,budget m e many]; omega

end ArcStock
