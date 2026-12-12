/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Inverting minimum certificate sizes for symmetric Boolean tables -/

@[expose] public section
namespace CertRun

/-- **A cost block repeats once per weight in its maximal constant run.**
A run with parameter $m$ has $m+1$ weights. The truth value alternates at successive
runs, so the run parameters and the initial Boolean specify the table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives bit certificates. This profile encoding is local. Defined here. -/
def blocks (n : Nat) : List Nat → List Nat
  | [] => [] | m::ms => List.replicate (m+1) (n-m)++blocks n ms

/-- **Minimum certificate sizes by Hamming weight determine a symmetric verdict up to complement.**
At weight $i$ let $l$ through $h$ be its maximal constant run in the weight table on
$n$ bits. Revealing $a$ ones and $b$ zeros leaves every weight from $a$ to $n-b$
possible. The shortest successful reveal has size $n-(h-l)$. Consequently each
run of $m+1$ weights contributes $m+1$ copies of cost $n-m$. The ordered report
recovers every run size, even when equal-sized consecutive runs have equal costs.
It cannot record the initial truth value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
text supplies the certificate model. The cost-profile inverse is local. Proved here. -/
theorem decode (n : Nat) :
    (∀ (f : Nat → Bool) l i h,l ≤ i → i ≤ h → h ≤ n →
      (∀ j,l ≤ j → j ≤ h → f j=f i) → (0 < l → f (l-1)≠f i) → (h < n → f (h+1)≠f i) →
      IsLeast {s | ∃ a b,a ≤ i ∧ b ≤ n-i ∧ a+b=s ∧ ∀ j,a ≤ j → j ≤ n-b → f j=f i} (n-(h-l))) ∧
    ∀ u v,(∀ m ∈ u,m ≤ n) → (∀ m ∈ v,m ≤ n) → (blocks n u=blocks n v ↔ u=v) := by
  constructor
  · intro f l i h li ih hn inside left right
    constructor
    · refine ⟨l,n-h,li,by omega,by omega,?_⟩; intro j jl jh; apply inside j jl; omega
    · rintro s ⟨a,b,ai,bi,rfl,ok⟩
      have lb : l ≤ a := by by_contra! less; exact left (by omega) (ok _ (by omega) (by omega))
      have rb : n-h ≤ b := by by_contra! less; exact right (by omega) (ok _ (by omega) (by omega))
      omega
  · intro u v cu cv; refine ⟨?_,fun h => h ▸ rfl⟩
    intro eq; induction u generalizing v with
    | nil => cases v with | nil => rfl | cons b v => simp [blocks,List.replicate_succ] at eq
    | cons a u ih => cases v with
      | nil => simp [blocks,List.replicate_succ] at eq
      | cons b v =>
        have head := congrArg List.head? eq; simp [blocks,List.replicate_succ] at head
        have ca := cu a (by simp); have cb := cv b (by simp); have ab : a=b := by omega
        subst b; change List.replicate (a+1) (n-a)++blocks n u=_ at eq
        exact congrArg (a::·) (ih v (fun m h => cu m (by simp [h])) (fun m h => cv m (by simp [h]))
          (List.append_cancel_left eq))

end CertRun
