/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Robust query prices along a width-two computation -/

@[expose] public section
namespace NarrowAudits
open Finset

/-- **A normalized gate records the two transitions away from the reference run.**
At each clock the reference input and the reference incoming and outgoing states are named
false. The other bit and the other state are named true. A gate itself is a map from incoming
state and bit to outgoing state; normalization requires the reference transition to be false.
This renaming may be different at every clock and does not require transitions to be reversible.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean computation.
The relative-state table is local. Defined here. -/
abbrev Gate := Bool → Bool → Bool

/-- **A modified input is evaluated from the same initial state as the reference.**
The finite set contains the positions where the supplied bit differs. At clock zero the
normalized state is false; at each next clock the indexed gate consumes the modification bit.
A true final state differs from the reference verdict for a normalized program.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit inputs. The
two-state execution is local. Defined here. -/
def run (g : ℕ → Gate) (S : Finset ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => g i (run g S i) (decide (i∈S))

/-- **A viable departure can create disagreement and keep it through every remaining clock.**
At the named clock in a finite two-state run, changing the reference bit must move from the
reference state to the other state. At each later clock at least one of its two inputs must
keep the other state off the reference path. Later choices need not use the changed input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean decisions.
The viable departure test is local. Defined here. -/
def viable (g : ℕ → Gate) (n j : ℕ) := j < n ∧ g j false true=true ∧
  ∀ i, j < i → i < n → g i true false = true ∨ g i true true = true

/-- **The departure set pays for its own departure and only the later forced changes.**
On a two-state program normalized to one reference path, include the chosen departure index
and every later index before the horizon at which the unchanged bit would reset the other
state to the reference. Viability, checked separately, ensures the changed input works there.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit tests. The
forced-reset set is local. Defined here. -/
def mask (g : ℕ → Gate) (n j : ℕ) := insert j ((range n).filter (fun i => j < i ∧ g i true false =
    false))

/-- **Every opposite verdict contains a departure set that itself reverses the verdict.**
Fix a finite horizon and a width-two verifier whose gates send the reference bit and state
to the reference state at every clock before the horizon. Every viable departure has a
realizing input differing exactly at its prescribed sites. Every input producing the other
final state differs at least at every prescribed site for some viable departure. This gives
the inclusion-minimal alternatives by removing redundant supersets; a departure set need
not be minimal merely because it is viable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean circuits.
The exact opposite-input cover is local. Proved here. -/
theorem alternatives (g : ℕ → Gate) (n : ℕ) (zero : ∀ i < n, g i false false = false) :
    (∀ j, viable g n j → run g (mask g n j) n=true) ∧
    ∀ S : Finset ℕ,run g S n=true → ∃ j,viable g n j ∧ mask g n j⊆S := by
  classical
  constructor
  · intro j h; obtain ⟨jn,leave,survive⟩:=h
    have path (i : ℕ) (bound : i ≤ n) : run g (mask g n j) i = decide (j < i) := by
      induction i with
      | zero => simp [run]
      | succ i ih =>
        rw [run,ih (by omega)]; rcases lt_trichotomy i j with l|e|r
        · simp [mask,show i≠j from l.ne,show ¬j < i by
            omega,show ¬j < i+1 by omega,zero i (by omega)]
        · subst i; simp [mask,leave]
        · have t:=survive i r (by omega)
          cases v:g i true false <;> simp_all [mask,Nat.ne_of_gt r] <;> omega
    simpa [jn] using path n le_rfl
  · intro S hit
    have nn : 0<n := by by_contra! h; obtain rfl:=Nat.le_zero.mp h; simp [run] at hit
    let Z:=(range n).filter (fun i => run g S i=false)
    have non : Z.Nonempty := ⟨0,by simp [Z,run,nn]⟩; let j:=Z.max' non
    have hj:=max'_mem Z non; obtain ⟨inr,atJ⟩:=mem_filter.mp hj; have jn:=mem_range.mp inr
    have on (i) (ji : j < i) (le : i ≤ n) : run g S i=true := by
      by_cases e:i=n; · simpa [e] using hit
      cases v:run g S i; swap; · rfl
      have m : i∈Z := mem_filter.mpr ⟨mem_range.mpr (by omega),v⟩; have h:=le_max' _ _ m; omega
    have depart:=on (j+1) (by omega) (by omega); rw [run,atJ] at depart
    have used : j∈S := by by_contra no; simp [no,zero j jn] at depart
    have lift i (ji : j < i) (le : i < n) : g i true (decide (i∈S))=true := by
      simpa only [run,on i ji le.le] using on (i+1) (by omega) le
    refine ⟨j,⟨jn,by simpa [used] using depart,?_⟩,?_⟩
    · intro i ji le; have h:=lift i ji le; by_cases m:i∈S <;> simp_all
    · intro i h; rcases mem_insert.mp h with rfl|m; · exact used
      obtain ⟨x,ji,no⟩:=mem_filter.mp m; have h:=lift i ji (mem_range.mp x)
      by_contra k; simp [k,no] at h

private def clock {D : ℕ} (k : Fin D) (t : ℕ) := ∑ j∈range t, if j%D=k.val then 1 else 0
private theorem mono {D : ℕ} (k : Fin D) : Monotone (clock k) := by
  apply monotone_nat_of_le_succ; intro t; simp only [clock,sum_range_succ]; omega
private theorem lap {D : ℕ} (k : Fin D) (s h : ℕ) : clock k (s+D*h)=clock k s+h := by
  have base : clock k D=1 := by
    unfold clock; rw [sum_eq_single k.val]
    · simp [Nat.mod_eq_of_lt k.isLt]
    · intro j hj ne; simp [Nat.mod_eq_of_lt (mem_range.mp hj),ne]
    · simp [k.isLt]
  have one (s) : clock k (s+D)=clock k s+1 := by
    induction s with
    | zero => simpa [clock] using base
    | succ s ih =>
      rw [show s+1+D=s+D+1 by omega]
      simp only [clock,sum_range_succ,Nat.add_mod_right] at *; omega
  induction h with | zero => simp | succ h ih => rw [Nat.mul_succ,←Nat.add_assoc,one,ih]; omega
private theorem total {D : ℕ} (pos : 0 < D) (s : ℕ) : ∑ k : Fin D, clock k s = s := by
  induction s with
  | zero => simp [clock]
  | succ s ih =>
    simp only [clock,sum_range_succ,sum_add_distrib] at *; rw [ih]; congr 1
    let a : Fin D:=⟨s%D,Nat.mod_lt _ pos⟩
    have eq (i : Fin D) : s%D=i.val ↔ i=a := ⟨fun e => Fin.ext e.symm,
        fun e => congrArg Fin.val e.symm⟩
    simp [eq]

/-- **A fractional robust audit splits into integral audits on the same coordinates.**
Fix a normalized finite width-two verifier and an integer separation threshold. A probe
menu must separate the reference from every input with the opposite verdict. Suppose a common
positive denominator scales rational probe multiplicities to nonnegative integers and every
opposite input carries at least that denominator times the threshold. There is a bank of that
many integer audit menus, each meeting the full threshold for every opposite input. Each
coordinate has exactly the original total stock across the bank, and each menu uses either
the rounded-down or rounded-up number on that coordinate. Nonnegative linear probe prices
therefore permit a robust integer menu no dearer than the fractional audit.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit probes. The
integral audit decomposition is local. Proved here. -/
theorem split (g : ℕ → Gate) (n : ℕ) (zero : ∀ i < n, g i false false = false)
    (D need : ℕ) (pos : 0 < D) (x : ℕ → ℕ)
    (valid : ∀ S : Finset ℕ,run g S n=true → D*need≤∑ j∈S,x j) :
    ∃ bank : Fin D → ℕ → ℕ, (∀ j,  (∑ k,bank k j)=x j) ∧
      (∀ k j, x j/D ≤ bank k j ∧ bank k j ≤ (x j+D-1)/D) ∧
      ∀ k S,run g S n=true → need≤∑ j∈S,bank k j := by
  classical
  let F := fun (j : ℕ) => (range n).filter (fun i => j ≤ i ∧ g i true false = false)
  let tail := fun j => ∑ i∈F j,x i
  let bank := fun (k : Fin D) j => clock k (tail (j+1)+x j)-clock k (tail (j+1))
  have round k j : clock k (tail (j+1))+bank k j=clock k (tail (j+1)+x j) := by
    dsimp only [bank]; have h:=mono k (show tail (j+1)≤tail (j+1)+x j by omega); omega
  have link j (lt : j < n) : F j=if g j true false=false then insert j (F (j+1)) else F (j+1) := by
    ext i; by_cases e:i=j <;> cases h:g j true false <;> simp_all [F] <;> omega
  have off j : j∉F (j+1) := by simp [F]
  have empty : F n=∅ := by ext i; simp [F]; omega
  have add (k : Fin D) (j) (jn : j≤n) : (∑ i∈F j,bank k i)=clock k (tail j) := by
    generalize eq:n-j=h
    induction h using Nat.strong_induction_on generalizing j with
    | ind h ih =>
      by_cases e:j=n; · subst j; simp [empty,tail,clock]
      have lt : j < n := by omega
      have old:=ih (n-(j+1)) (by omega) (j+1) (by omega) rfl
      by_cases hit:g j true false=false
      · have step:=link j lt; rw [ite_eq_left hit] at step
        have t : tail j=x j+tail (j+1) := by dsimp only [tail]; rw [step,sum_insert (off j)]
        rw [step,sum_insert (off j),old,t,add_comm (x j),add_comm (bank k j),round]
      · have step:=link j lt; rw [ite_eq_right hit] at step; simpa [tail,step] using old
  have repr j : mask g n j=insert j (F (j+1)) := by unfold mask; rfl
  refine ⟨bank,?_,?_,?_⟩
  · intro j; have h:=sum_congr (s₁:=univ) rfl (fun k _ => round k j)
    rw [sum_add_distrib,total pos,total pos] at h; omega
  · intro k j; have h:=round k j; let a:=tail (j+1)
    have l:=mono k (show a+D*(x j/D)≤a+x j by
      have t:=Nat.div_mul_le_self (x j) D; rw [mul_comm D]; omega)
    have hi : x j≤D*((x j+D-1)/D) := by
      have div:=Nat.mod_add_div (x j+D-1) D; have lt:=Nat.mod_lt (x j+D-1) pos; omega
    have u:=mono k (show a+x j≤a+D*((x j+D-1)/D) by
      omega); rw [lap] at l u; change clock k a+_=clock k (a+x j) at h; omega
  · intro k S bad; obtain ⟨j,vi,sub⟩:=(alternatives g n zero).2 S bad
    have cap:=valid (mask g n j) ((alternatives g n zero).1 j vi)
    rw [repr,sum_insert (off j)] at cap; change D*need≤x j+tail (j+1) at cap
    have enough:=mono k (show D*need≤tail (j+1)+x j by omega)
    have period : clock k (D*need)=need := by simpa [clock] using lap k 0 need
    rw [period] at enough; have h:=round k j
    apply le_trans (b:=∑ i∈mask g n j,bank k i) _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _))
    rw [repr,sum_insert (off j),add k (j+1) vi.1]; omega


/-- **A bulk audit has an integer robust menu no dearer than its average price.**
For a finite normalized width-two run fix a nonnegative integer price per inspected bit,
a positive common denominator and a required separation. Assume every opposite input meets
the scaled separation with the given bulk probe counts. One integer menu meets it without
scaling and its total price, multiplied by the denominator, is at most the bulk price.
Each multiplicity is between its floor and ceiling. In particular a required separation of
$2e+1$ distinguishes the reference transcript from every opposite one after $e$ answer errors.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies query bits. The
robust price comparison is local. Proved here. -/
theorem price (g : ℕ → Gate) (n : ℕ) (zero : ∀ i < n, g i false false = false)
    (D need : ℕ) (pos : 0 < D) (x cost : ℕ → ℕ)
    (valid : ∀ S : Finset ℕ, run g S n = true → D * need ≤ ∑ j ∈ S, x j) :
    ∃ y : ℕ → ℕ, (∀ S : Finset ℕ, run g S n = true → need ≤ ∑ j ∈ S, y j) ∧
      (∀ j, x j / D ≤ y j ∧ y j ≤ (x j + D - 1) / D) ∧
      D * (∑ j ∈ range n, cost j * y j) ≤ ∑ j ∈ range n, cost j * x j := by
  obtain ⟨B,total,bounds,safe⟩ := split g n zero D need pos x valid
  let pay := fun k => ∑ j ∈ range n, cost j*B k j
  have eq : (∑ k, pay k) = ∑ j ∈ range n, cost j * x j := by
    dsimp only [pay]; rw [sum_comm]; simp_rw [←mul_sum,total]
  have one : (univ : Finset (Fin D)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  have upper : (∑ k, D*pay k) ≤ ∑ _k : Fin D, (∑ j ∈ range n, cost j * x j) := by
    rw [←mul_sum,eq]; simp
  obtain ⟨k,_,fit⟩ := exists_le_of_sum_le one upper
  exact ⟨B k,safe k,bounds k,fit⟩

end NarrowAudits
