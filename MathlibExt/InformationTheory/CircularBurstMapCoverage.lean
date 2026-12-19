/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

namespace InformationTheory
open Finset

private def hit (w : ℕ) (g : List ℕ) := (g.map fun n => min n w).sum
private lemma hit_bounds (w : ℕ) (g : List ℕ) :
    hit w g ≤ g.sum ∧ hit w g ≤ g.length*w ∧
      (hit w g=g.sum ↔ ∀ n ∈ g,n≤w) ∧ (hit w g=g.length*w ↔ ∀ n ∈ g,w≤n) := by
  induction g with
  | nil => simp [hit]
  | cons n g ih =>
    simp only [hit,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      List.forall_mem_cons] at *
    rcases ih with ⟨l,r,el,er⟩
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [←el]; omega
    · rw [←er]; omega

private lemma clustered (w : ℕ) (hw : 0 < w) (g : List ℕ) (hg : ∀ n ∈ g, 0 < n) :
    min w (1+(g.sum-g.length)) + g.length ≤ 1+hit w g := by
  induction g with
  | nil => simp [hit]
  | cons n g ih =>
    have np := hg n (by simp); have tail := ih (fun i hi => hg i (List.mem_cons_of_mem _ hi))
    have len : g.length ≤ g.sum := by
      have h := (hit_bounds 1 g).2.2.2.mpr (fun i hi => hg i (List.mem_cons_of_mem _ hi))
      have b := (hit_bounds 1 g).1; omega
    change min w (1+(n+g.sum-(g.length+1)))+(g.length+1) ≤ 1+(min n w+hit w g)
    omega

/-- **Best and worst gap placements for a circular code with uniform forward noise.**
On a circle of $N$ positions use $M$ distinct code letters. Forward noise is uniform on
$0,\ldots,w-1$, with $1\le w\le N$. In each gap a received position is reachable if and
only if its offset from the preceding letter is less than $w$. Choosing that preceding
letter on reachable positions gives one correct message/noise pair per covered position.
The maximum possible count is $\min(N,Mw)$ and the minimum is $\min(N,M+w-1)$. The
probability of success for equiprobable messages is the count divided by $Mw$. Balanced
gaps attain the maximum; a single long gap and unit gaps attain the minimum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.3, p. 460 (a one-use neighboring-letter channel).
Proved here: the circular forward-noise coverage extrema and all maximizing gap criteria.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem circular_burst_map_coverage (N M w : ℕ) (hm : 0 < M) (fit : M ≤ N)
    (hw : 0 < w) :
    let good := fun g : List ℕ => g.length=M ∧ g.sum=N ∧ ∀ n ∈ g,0<n
    let C := fun g : List ℕ => (g.map fun n => ((range n).filter fun j => j<w).card).sum
    let available := {v | ∃ g,good g ∧ C g=v}
    IsGreatest available (min N (M*w)) ∧ IsLeast available (min N (M+w-1)) ∧
      ∀ g,good g → (C g=min N (M*w) ↔ if N≤M*w then ∀ n ∈ g,n≤w else ∀ n ∈ g,w≤n) := by
  intro good C available
  have form (g : List ℕ) : C g=hit w g := by
    have f (n : ℕ) : ((range n).filter fun j => j<w)=range (min n w) := by ext j; simp
    dsimp only [C,hit]; simp_rw [f,card_range]
  have crit g (h : good g) : C g=min N (M*w) ↔ if N≤M*w then ∀ n ∈ g,n≤w else ∀ n ∈ g,w≤n := by
    rw [form]; rcases h with ⟨len,sum,_⟩; have b := hit_bounds w g; rw [len,sum] at b
    by_cases le : N≤M*w
    · rw [ite_eq_left le,min_eq_left le]; exact b.2.2.1
    · rw [ite_eq_right le,min_eq_right (le_of_not_ge le)]; exact b.2.2.2
  let q := N/M; let r := N%M; let B := List.replicate r (q+1) ++ List.replicate (M-r) q
  have rm : r<M := Nat.mod_lt _ hm; have qp : 0<q := Nat.div_pos fit hm
  have eqN : r+M*q=N := Nat.mod_add_div _ _
  have gb : good B := by
    refine ⟨?_,?_,?_⟩
    · simp [B]; omega
    · simp only [List.sum_append,List.sum_replicate,smul_eq_mul,Nat.mul_add,mul_one,B]
      have z : (M-r)*q+r*q=M*q := by rw [←Nat.add_mul]; congr 1; omega
      omega
    · intro n hn; simp only [List.mem_append,List.mem_replicate,ne_eq,B] at hn
      rcases hn with h|h <;> omega
  have maxB : C B=min N (M*w) := by
    apply (crit B gb).mpr; by_cases le : N≤M*w
    · simp only [ite_eq_left le]; intro n hn
      simp only [List.mem_append,List.mem_replicate,ne_eq,B] at hn
      have b : q≤w := by by_contra! bad; have := Nat.mul_lt_mul_of_pos_left bad hm; omega
      rcases hn with h|h
      · by_cases eq : q=w; · rw [eq] at eqN; omega
        omega
      · omega
    · simp only [ite_eq_right le]; intro n hn
      simp only [List.mem_append,List.mem_replicate,ne_eq,B] at hn
      have b : w≤q := by
        by_contra! bad; have z := Nat.mul_le_mul_left M (show q+1≤w by omega)
        rw [Nat.mul_add,Nat.mul_one] at z; omega
      rcases hn with h|h <;> omega
  let G := (1+(N-M))::List.replicate (M-1) 1
  have gg : good G := by refine ⟨?_,?_,?_⟩ <;> simp [G] <;> omega
  have minG : C G=min N (M+w-1) := by rw [form]; simp [hit,G,min_eq_left (show 1≤w by omega)]; omega
  refine ⟨⟨⟨B,gb,maxB⟩,?_⟩,⟨⟨G,gg,minG⟩,?_⟩,crit⟩
  · rintro _ ⟨g,h,rfl⟩; rw [form]; have b := hit_bounds w g; rw [h.1,h.2.1] at b; omega
  · rintro _ ⟨g,h,rfl⟩; rw [form]; have b := clustered w hw g h.2.2
    rw [h.1,h.2.1] at b; omega

end InformationTheory
