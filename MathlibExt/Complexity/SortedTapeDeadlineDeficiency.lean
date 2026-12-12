/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Matching finite randomized runtimes to prescribed cutoff budgets -/

@[expose] public section
namespace TapeCutoff
open Finset

/-- **The cumulative count is the number of entries not exceeding the given time.**
Each position has unit weight. Ties at the time threshold are included.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses placing a time
limit on a randomized computation. Defined here. -/
def cdf {n : Nat} (x : Fin n → Nat) (t : Nat) := (univ.filter (fun i => x i≤t)).card

/-- **The late count charges a tape only when its runtime strictly exceeds its assigned timeout.**
The permutation sends each deadline index to the corresponding runtime index. This
models a coupling of known marginals; it does not provide an online runtime predictor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes time truncation.
Defined here. -/
def late {n : Nat} (r d : Fin n → Nat) (p : Equiv.Perm (Fin n)) :=
  (univ.filter (fun i => d i<r (p i))).card

/-- **The least late count is the largest cumulative deadline shortfall.**
For two nondecreasing lists of natural runtimes and deadlines of the same length, the
least number of late assignments over all permutations equals the largest excess of due
deadlines over available runtimes, truncated at zero. It suffices to check the deadline
values. A cyclic shift by the shortfall realizes the optimum on the sorted lists.
Repeated times are allowed, and the empty pool has minimum zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses stopping a run at
a time limit. Proved here. -/
theorem optimum {n : Nat} (r d : Fin n → Nat) (hr : Monotone r) (hd : Monotone d) :
    let D := univ.sup (fun i => cdf d (d i)-cdf r (d i))
    (∀ t, cdf d t-cdf r t≤D) ∧ IsLeast (Set.range (late r d)) D ∧
    ∃ p : Equiv.Perm (Fin n), late r d p=D ∧ ∀ i, ((p i).val+D)%n=i.val := by
  classical
  intro D
  have lower (p : Equiv.Perm (Fin n)) (t : Nat) : cdf d t≤late r d p+cdf r t := by
    let R := univ.filter (fun i => r i≤t)
    let L := univ.filter (fun i => d i<r (p i))
    let P := univ.filter (fun i => r (p i)≤t)
    have cp : P.card=R.card := by
      apply card_bij (fun i _ => p i)
      · simp [P,R]
      · exact fun _ _ _ _ h => p.injective h
      · intro i m; refine ⟨p.symm i,?_,by simp⟩; simpa [P,R] using m
    have sub : univ.filter (fun i => d i≤t) ⊆ L ∪ P := by intro i; simp [L,P]; omega
    exact (card_le_card sub).trans ((card_union_le ..).trans_eq (congrArg (L.card+·) cp))
  have lo (p : Equiv.Perm (Fin n)) : D≤late r d p := by
    apply Finset.sup_le; intro i _; have := lower p (d i); omega
  have optimal : ∃ p : Equiv.Perm (Fin n), late r d p=D ∧ ∀ i, ((p i).val+D)%n=i.val := by
    by_cases full : n≤D
    · have cap : late r d (Equiv.refl _)≤n := by
        unfold late; exact (card_le_univ _).trans_eq (Fintype.card_fin n)
      have e := lo (Equiv.refl _); have nd : D=n := by omega
      refine ⟨Equiv.refl _,by omega,?_⟩; intro i; simp [nd,Nat.mod_eq_of_lt i.isLt]
    · have dn : D<n := by omega
      have : NeZero n := ⟨by omega⟩
      let sh : Fin n := ⟨D,dn⟩
      let p : Equiv.Perm (Fin n) := (Equiv.addRight sh).symm
      have on (i : Fin n) (after : D ≤ i.val) : r (p i)≤d i := by
        let j : Fin n := ⟨i.val-D,by omega⟩
        have addr : (Equiv.addRight sh) j=i := by
          apply Fin.ext; change (i.val-D+D)%n=i.val
          rw [Nat.sub_add_cancel after,Nat.mod_eq_of_lt i.isLt]
        have eq : p i=j := (Equiv.symm_apply_eq ..).2 addr.symm
        rw [eq]; by_contra! slow
        have before : univ.filter (fun a => r a≤d i) ⊆ Iio j := by
          intro a h; have le := (mem_filter.mp h).2; apply mem_Iio.mpr
          by_contra! back; have := hr back; omega
        have due : Iic i ⊆ univ.filter (fun a => d a≤d i) := by
          intro a h; exact mem_filter.mpr ⟨mem_univ _,hd (mem_Iic.mp h)⟩
        have a := card_le_card before; have b := card_le_card due
        have c : cdf d (d i)-cdf r (d i)≤D :=
          Finset.le_sup (f:=fun k => cdf d (d k)-cdf r (d k)) (mem_univ i)
        simp only [Fin.card_Iio,Fin.card_Iic] at a b; unfold cdf at c
        change (univ.filter (fun x => r x≤d i)).card ≤ i.val-D at a; omega
      refine ⟨p,Nat.le_antisymm ?_ (lo _),fun i =>
        congrArg Fin.val ((Equiv.addRight sh).apply_symm_apply i)⟩
      have sub : univ.filter (fun i => d i<r (p i)) ⊆ Iio sh := by
        intro i m; apply mem_Iio.mpr; by_contra! le
        have := on i le; have := (mem_filter.mp m).2; omega
      simpa [late,sh] using card_le_card sub
  obtain ⟨p,h,cyc⟩ := optimal
  exact ⟨fun t => by have := lower p t; omega,⟨⟨p,h⟩,by rintro _ ⟨q,rfl⟩; exact lo q⟩,p,h,cyc⟩

end TapeCutoff
