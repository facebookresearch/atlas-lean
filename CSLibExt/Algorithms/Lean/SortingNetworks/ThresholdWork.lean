/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.SortingNetworks.ZeroOne
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Threshold decomposition of work at individual comparators -/

@[expose] public section
namespace NetworkWork
open Cslib.Algorithms.Lean.SortingNetworks Finset

/-- **An execution log records a charge on the two incoming values at each comparator.**
After charging the comparator, the smaller value occupies its first wire. Equal inputs
and comparators naming the same wire are permitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, gate evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes evaluation of
Boolean circuits. Defined here. -/
def log {n : Nat} {A : Type*} [LinearOrder A] (fee : A → A → Nat) :
    Network n → (Fin n → A) → List Nat
  | [],_ => []
  | (i,j)::s,v => fee (v i) (v j)::log fee s (comparator i j v)

/-- **An input threshold labels exactly the wire values greater than its cut.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, gate evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean gate values.
Defined here. -/
def cut (t x : Nat) := decide (t<x)

/-- **The numerical displacement bill is the sum of the Boolean swap bills across thresholds.**
For natural inputs bounded by $H$, thresholds run from $0$ through $H-1$; none are used
if $H=0$. A strict reversal of incoming values $a>b$ charges $a-b$, not one. The identity holds
for every comparator separately and for every prefix, on any bounded input, whether or
not the network sorts. Empty networks give zero total work.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, gate evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes gate evaluation.
Proved here. -/
theorem work {n : Nat} (net : Network n) (v : Fin n → Nat) (H : Nat) (bound : ∀ i, v i ≤ H) :
    let fee := fun a b : Bool => (a && !b).toNat
    let x := log (· - ·) net v
    let y := fun t => log fee net (cut t ∘ v)
    (∀ i : Nat,x[i]?.getD 0=∑ t ∈ range H,(y t)[i]?.getD 0) ∧
      ∀ k,(x.take k).sum=∑ t ∈ range H,((y t).take k).sum := by
  intro fee x y
  have mono (t) : Monotone (cut t) := by
    intro a b h; simp only [cut,Bool.le_iff_imp,decide_eq_true_eq]; omega
  have layer (a b : Nat) (ha : a≤H) : a-b=∑ t ∈ range H,fee (cut t a) (cut t b) := by
    have term (t) : fee (cut t a) (cut t b)=if b≤t ∧ t<a then 1 else 0 := by
      by_cases x : t<a <;> by_cases y : t<b <;> simp [fee,cut,x,y]
    simp_rw [term]; rw [sum_boole]; have eq : (range H).filter (fun t => b≤t ∧ t<a)=Ico b a := by
      ext t; simp; omega
    rw [eq,Nat.card_Ico]; rfl
  have both (s : Network n) (z : Fin n → Nat) (h : ∀ i,z i≤H) :
      (∀ i : Nat,(log (· - ·) s z)[i]?.getD 0=∑ t ∈ range H,(log fee s (cut t ∘ z))[i]?.getD 0) ∧
      ∀ k,((log (· - ·) s z).take k).sum=∑ t ∈ range H,((log fee s (cut t ∘ z)).take k).sum := by
    induction s generalizing z with
    | nil => simp [log]
    | cons c s ih =>
      obtain ⟨i,j⟩ := c; let next := comparator i j z
      have bounded (a) : next a≤H := by simp only [next,comparator]; split_ifs <;> grind
      obtain ⟨idx,pre⟩ := ih next bounded; constructor
      · intro p; cases p with
        | zero => simpa [log] using layer (z i) (z j) (h i)
        | succ p => simpa only [log,List.getElem?_cons_succ,comparator_comp (mono _)] using idx p
      · intro k; cases k with
        | zero => simp
        | succ k => simp only [log,List.take_succ_cons,List.sum_cons,Function.comp_apply,
                      comparator_comp (mono _),sum_add_distrib]
                    rw [layer (z i) (z j) (h i),pre]
  exact both net v bound

end NetworkWork
