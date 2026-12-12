/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Static matching of complete traces at every prefix length -/

@[expose] public section
namespace PrefixMatch
open Finset Equiv

/-- **A bucket contains the named traces with a specified truncated prefix.**
The depth is a truncation bound: a shorter complete trace is not padded with letters.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite computation
paths. The seed bucket is local. Defined here. -/
def bucket {I A : Type*} [Fintype I] [DecidableEq A] (X : I → List A) (k : Nat) (b : List A) :=
  univ.filter (fun i => (X i).take k=b)

/-- **One seed permutation attains the marginal overlap for every prefix bucket at every depth.**
Match two equal-size named populations of complete traces. For every requested prefix
length and prefix value, the common matched mass is the lesser bucket population,
which no matching can exceed. Matching is offline: the choice may depend on whole
traces, and there is no restriction to stepwise couplings of transition kernels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook gives finite probabilistic
paths. The simultaneous static matching is local. Proved here. -/
theorem simultaneous {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A] (X Y : I → List A)
    (h : Nat) : ∃ p : Perm I,∀ k ≤ h,∀ b,
      ((bucket X k b) ∩ (bucket (Y ∘ p) k b)).card=min (bucket X k b).card (bucket Y k b).card := by
  classical
  let m (k : Nat) (i j : I) : Nat := if (X i).take k=(Y j).take k then 1 else 0
  let level (p : Perm I) k := ∑ i,m k i (p i)
  let score (p : Perm I) := ∑ k ∈ range (h+1),level p k
  obtain ⟨p,_,best⟩ := exists_max_image (univ : Finset (Perm I)) score ⟨1,mem_univ _⟩
  refine ⟨p,?_⟩; intro k kh b
  let L := bucket X k b; let R := bucket (Y ∘ p) k b
  have right : R.card=(bucket Y k b).card := by
    apply card_bij (fun i _ => p i)
    · intro i im; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp im).2⟩
    · intro _ _ _ _ e; exact p.injective e
    · intro j jm; exact ⟨p.symm j,by simpa [R,bucket] using jm,by simp⟩
  change (L ∩ R).card=min L.card _; rw [←right]
  have upper := le_min (card_le_card (inter_subset_left (s₂:=R) (s₁:=L)))
    (card_le_card inter_subset_right)
  by_contra ne; have less : (L ∩ R).card < min L.card R.card := lt_of_le_of_ne upper ne
  have findL : ∃ i,i ∈ L ∧ i ∉ R := by
    by_contra! sub; have eq := inter_eq_left.mpr sub; rw [eq] at less; omega
  have findR : ∃ j,j ∈ R ∧ j ∉ L := by
    by_contra! sub; have eq := inter_eq_right.mpr sub; rw [eq] at less; omega
  obtain ⟨i,il,ir⟩ := findL; obtain ⟨j,jr,jl⟩ := findR
  have diff : i≠j := fun e => ir (e ▸ jr)
  have xi : (X i).take k=b := (mem_filter.mp il).2
  have yj : (Y (p j)).take k=b := (mem_filter.mp jr).2
  have yi : (Y (p i)).take k≠b := fun e => ir (mem_filter.mpr ⟨mem_univ _,e⟩)
  have xj : (X j).take k≠b := fun e => jl (mem_filter.mpr ⟨mem_univ _,e⟩)
  have trim {s t : List A} {l k : Nat} (le : l ≤ k) (eq : s.take k=t.take k) :
      s.take l=t.take l := by
    simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take l) eq
  let q : Perm I := (swap i j).trans p
  have pair (t : Nat) : level q t+(m t i (p i)+m t j (p j))=
      level p t+(m t i (p j)+m t j (p i)) := by
    let U := (univ : Finset I).erase i
    have jm : j ∈ U := mem_erase.mpr ⟨Ne.symm diff,mem_univ _⟩
    have rem : (∑ z ∈ U.erase j,m t z (q z))=∑ z ∈ U.erase j,m t z (p z) := by
      apply sum_congr rfl; intro z zm; have zj := (mem_erase.mp zm).1
      have zi := (mem_erase.mp (mem_erase.mp zm).2).1
      simp [q,swap_apply_of_ne_of_ne zi zj]
    have tally (r : Perm I) : level r t=(∑ z ∈ U.erase j,m t z (r z))+m t j (r j)+m t i (r i) := by
      rw [sum_erase_add _ _ jm,sum_erase_add _ _ (mem_univ i)]
    rw [tally,tally,rem]; simp only [q,Equiv.trans_apply,swap_apply_left,swap_apply_right]; omega
  have atK : level p k < level q k := by
    have old₁ : (X i).take k≠(Y (p i)).take k := by grind
    have old₂ : (X j).take k≠(Y (p j)).take k := by grind
    have eq := pair k; simp only [m,ite_eq_right old₁,ite_eq_right old₂,xi,yj,ite_true] at eq; omega
  have good (t) : level p t ≤ level q t := by
    have eq := pair t; by_cases pre : t ≤ k
    · have common := trim pre (xi.trans yj.symm)
      dsimp only [m] at eq; rw [ite_eq_left common] at eq
      split_ifs at eq <;> first | omega | grind
    · have a : (X i).take t≠(Y (p i)).take t := fun same =>
        yi ((trim (by omega) same).symm.trans xi)
      have c : (X j).take t≠(Y (p j)).take t := fun same => xj ((trim (by omega) same).trans yj)
      simp only [m,ite_eq_right a,ite_eq_right c] at eq; omega
  have worse : score p < score q := sum_lt_sum (fun t _ => good t) ⟨k,mem_range.mpr (by omega),atK⟩
  exact (best q (mem_univ _)).not_gt worse

end PrefixMatch
