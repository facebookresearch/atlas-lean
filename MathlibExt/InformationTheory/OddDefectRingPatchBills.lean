/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic

/-!
# Prices of odd-defect ring repairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The odd-defect repair model and the full location-price profile are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OddDefectRingPatchBills
open Finset

/-- **Prefix parity before a site of a binary defect pattern.** Edge $i$ joins
site $i$ to the next site. The last edge returns to site zero. A true edge indicator
charges that edge once and toggles both of its ends.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing sites.
This parity coordinate for adjacent-pair corrections is defined here. -/
def parity (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => parity b i ^^ b i

/-- **One prefix cost scan prices all singleton locations of an odd defect ring.**
Assume at least three sites and odd total parity. For a fixed singleton site, both
compatible edge masks and only those masks are obtained from one explicit prefix
mask and its complement, ignoring sites outside the ring. Charge arbitrary integer
edge prices and a location-dependent singleton price. The smaller of two complementary
edge bills is attained, with both attainable even if they tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing sites.
The singleton-location scan and exact attainable prices for weighted ring patches are derived
here. -/
theorem price (n : ℕ) (b : ℕ → Bool) (w c : ℕ → ℤ) (size : 3 ≤ n) (odd : parity b n = true) :
    let atSite := fun (j : ℕ) (e : ℕ → Bool) ↦ ∀ i<n,
      (e ((i+n-1)%n) ^^ e i ^^ decide (i=j))=b i
    let bit := fun i ↦ !(parity b (i+1))
    let cost := fun (e : ℕ → Bool) ↦ ∑ i∈range n,if e i then w i else 0
    let off := fun j ↦ cost bit+∑ i∈range j,if bit i then -w i else w i
    ∀ j<n,(∀ e,atSite j e ↔ ∃ t : Bool,∀ i<n,e i=(bit i ^^ decide (i<j) ^^ t)) ∧
      {z : ℤ | ∃ e,atSite j e ∧ z=c j+cost e}=
        {c j+off j,c j+((∑ i∈range n,w i)-off j)} := by
  intro atSite bit cost off j hj
  let mask := fun (t : Bool) i ↦ bit i ^^ decide (i<j) ^^ t
  have cancel (p u v q : Bool) (h : (p ^^ u ^^ q)=(p ^^ v ^^ q)) : u=v := by
    revert h; decide +revert
  have cut (i : ℕ) : decide (i<j)=(decide (i+1<j) ^^ decide (i+1=j)) := by
    rcases lt_trichotomy (i+1) j with h|h|h
    · simp [h,show i<j by omega,show i+1≠j by omega]
    · simp [h,show i<j by omega]
    · simp [show ¬i<j by omega,show ¬i+1<j by omega,show i+1≠j by omega]
  have edge (p t x l c : Bool) :
      ((!p ^^ (l ^^ c) ^^ t) ^^ (!(p ^^ x) ^^ l ^^ t) ^^ c)=x := by
    decide +revert
  have step i t (hi : i<n) : (mask t ((i+n-1)%n) ^^ mask t i ^^ decide (i=j))=b i := by
    cases i with
    | zero =>
      have prev : (0+n-1)%n=n-1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have last : mask t (n-1)=t := by
        simp [mask,bit,show n-1+1=n by omega,odd,show ¬n-1<j by omega]
      rw [prev,last]
      change (t ^^ (!((false:Bool) ^^ b 0) ^^ decide (0<j) ^^ t) ^^ decide (0=j))=b 0
      have h : ∀ x t c : Bool,(t ^^ (!(false ^^ x) ^^ !c ^^ t) ^^ c)=x := by decide
      rw [show decide (0<j)= !decide (0=j) by
        by_cases e : j=0
        · simp [e]
        · simp [show 0<j by omega,Ne.symm e]]
      exact h _ _ _
    | succ i =>
      have k : (i+1+n-1)%n=i := by
        rw [show i+1+n-1=i+n by omega,Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [k]; dsimp only [mask,bit]; rw [cut i]
      exact edge _ _ _ _ _
  have classify e : atSite j e ↔ ∃ t,∀ i<n,e i=mask t i := by
    constructor
    · intro h; let t := e (n-1); refine ⟨t,?_⟩
      intro i; induction i with
      | zero =>
        intro hi; have z := h 0 hi; have k := step 0 t hi
        have prev : (0+n-1)%n=n-1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have m : mask t (n-1)=e (n-1) := by
          simp [mask,bit,show n-1+1=n by omega,odd,show ¬n-1<j by omega,t]
        rw [prev,m] at k; rw [prev] at z; exact cancel _ _ _ _ (z.trans k.symm)
      | succ i ih =>
        intro hi; have z := h (i+1) hi; have k := step (i+1) t hi
        have prev : (i+1+n-1)%n=i := by
          rw [show i+1+n-1=i+n by omega,Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [prev,ih (by omega)] at z; rw [prev] at k; exact cancel _ _ _ _ (z.trans k.symm)
    · rintro ⟨t,h⟩ i hi; rw [h _ (Nat.mod_lt _ (by omega)),h _ hi]; exact step i t hi
  have base : cost (mask false)=off j := by
    let a := fun i ↦ if bit i then -w i else w i
    have extra (k : ℕ) (hk : j≤k) : (∑ i∈range k,if i<j then a i else 0)=∑ i∈range j,a i := by
      induction k,hk using Nat.le_induction with
      | base => exact sum_congr rfl (fun i hi ↦ ite_eq_left (mem_range.mp hi))
      | succ k hk ih => rw [sum_range_succ,ite_eq_right (by omega),add_zero,ih]
    dsimp only [off,cost]; rw [←extra n hj.le,←sum_add_distrib]; apply sum_congr rfl
    intro i _; dsimp [mask,a]; by_cases k : i<j <;> by_cases u : bit i = true <;> simp [k,u]
  have comp : cost (mask true)=(∑ i∈range n,w i)-off j := by
    rw [←base,eq_sub_iff_add_eq]; dsimp only [cost]; rw [←sum_add_distrib]; apply sum_congr rfl
    intro i _; simp only [mask]; by_cases k : (bit i ^^ decide (i<j)) = true <;> simp [k]
  refine ⟨classify,?_⟩; ext z
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨e,h,rfl⟩; obtain ⟨t,H⟩ := (classify e).mp h
    have val : cost e=cost (mask t) := sum_congr rfl (fun i hi ↦ by rw [H i (mem_range.mp hi)])
    cases t
    · exact Or.inl (congrArg (c j+·) (val.trans base))
    · exact Or.inr (congrArg (c j+·) (val.trans comp))
  · rintro (rfl|rfl)
    · exact ⟨mask false,(classify _).mpr ⟨false,fun _ _ ↦ rfl⟩,by rw [base]⟩
    · exact ⟨mask true,(classify _).mpr ⟨true,fun _ _ ↦ rfl⟩,by rw [comp]⟩

end MathlibExt.InformationTheory.OddDefectRingPatchBills
