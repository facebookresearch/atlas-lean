/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Residue holes for a flat two-block population

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan defines block sources through conditional entropy bounds.
The finite-ticket denominator spectrum with one extra first label is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles

/-- **Uniform two-block ticket populations with one extra first label.** Each list
entry is a row of distinct tickets, zero for a label not used. A first atom cannot
exceed $1/a$ of the population and a used conditional row must contain at least $b$
second labels. Second labels are plentiful, so the row lengths describe an actual
flat population without fractional deletion or replacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan defines block sources by conditional entropy
requirements. This integer realization model with one spare first label is defined here. -/
def fits (a b N : ℕ) := ∃ xs : List ℕ,xs.length=a+1 ∧ xs.sum=N ∧
  ∀ x∈xs,(x=0 ∨ b≤x) ∧ a*x≤N

private theorem fill (n l h T : ℕ) (ok : l ≤ h) (low : n * l ≤ T) (high : T ≤ n * h) :
    ∃ xs : List ℕ,xs.length=n ∧ xs.sum=T ∧ ∀ x∈xs,l≤x ∧ x≤h := by
  induction n generalizing T with
  | zero => simp only [Nat.zero_mul, Nat.le_zero] at high; subst T; exact ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at low high; let k := max l (T-n*h)
    have room := Nat.mul_le_mul_left n ok
    have a : l≤k ∧ k≤h ∧ k≤T ∧ n*l≤T-k ∧ T-k≤n*h := by dsimp only [k]; omega
    obtain ⟨xs,len,sum,bounds⟩ := ih (T-k) a.2.2.2.1 a.2.2.2.2
    refine ⟨k::xs,by simp [len],by simp [sum]; omega,?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl|m; · exact ⟨a.1,a.2.1⟩
    exact bounds _ m

/-- **Off-multiple ticket totals force all rows and have two sharp lower thresholds.**
Write a positive total as $aq+r$ with $0\le r<a$, with positive marginal denominator $a$.
For a block source use positive $b$; the count identity also allows zero. At residue zero the
quotient need only reach $b$. At a nonzero residue the quotient must reach that residue and the
total must cover the lower conditional quota in every one of the $a+1$ rows. The
conditions are sufficient for literal integer ticket counts at every residue.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189. Vadhan defines the conditional min-entropy of blocks. The
denominator holes for this one-extra-label flat population are derived here. -/
theorem spectrum (a b q r : ℕ) (hr : r < a) (live : 0 < a * q + r) :
    fits a b (a*q+r) ↔ (r=0 ∧ b≤q) ∨ (0<r ∧ r≤q ∧ (a+1)*b≤a*q+r) := by
  have cap x : a*x≤a*q+r ↔ x≤q := by
    constructor
    · intro h; by_contra! n; have k := Nat.mul_le_mul_left a n; rw [Nat.mul_succ] at k; omega
    · intro h; exact (Nat.mul_le_mul_left a h).trans (by omega)
  constructor
  · rintro ⟨xs,len,mass,ok⟩; have bounded x (h : x∈xs) := (cap x).mp (ok x h).2
    by_cases z : r=0
    · left; refine ⟨z,?_⟩; by_contra! bad
      have zero x (h : x∈xs) : x≤0 := by
        rcases (ok x h).1 with eq|lo <;> have := bounded x h <;> omega
      have h := xs.sum_le_length_nsmul 0 zero
      change xs.sum≤xs.length*0 at h; rw [mass,Nat.mul_zero] at h; omega
    · right; have upper := xs.sum_le_length_nsmul q bounded
      change xs.sum≤xs.length*q at upper; rw [len,mass,Nat.succ_mul] at upper
      have positive x (hx : x∈xs) : b≤x := by
        rcases (ok x hx).1 with eq|lo; swap; · exact lo
        subst x; let ys := xs.erase 0
        have ln : ys.length=a := by simp [ys,List.length_erase_of_mem hx,len]
        have sm : ys.sum=xs.sum := by
          have p := (List.perm_cons_erase hx).sum_eq; simpa [ys] using p.symm
        have h := ys.sum_le_length_nsmul q (fun j m ↦ bounded j (List.mem_of_mem_erase m))
        change ys.sum≤ys.length*q at h; rw [ln,sm,mass] at h; omega
      have lower (v : List ℕ) (h : ∀ i∈v, b ≤ i) : v.length*b≤v.sum := by
        induction v with
        | nil => simp
        | cons x xs ih =>
          have l := h x (by simp); have i := ih (fun j hj ↦ h j (by simp [hj]))
          simp only [List.length_cons,List.sum_cons,Nat.succ_mul]; omega
      have small := lower xs positive; rw [len,mass] at small
      exact ⟨by omega,by omega,small⟩
  · rintro (⟨rfl,lower⟩|⟨pos,rr,lo⟩)
    · refine ⟨0::List.replicate a q,by simp,by simp,?_⟩
      intro x hx; simp only [List.mem_cons,List.mem_replicate] at hx
      rcases hx with rfl|⟨_,rfl⟩ <;> simp [lower]
    · have hi : a*q+r≤(a+1)*q := by rw [Nat.succ_mul]; omega
      have bq : b≤q := Nat.le_of_mul_le_mul_left (lo.trans hi) (Nat.succ_pos a)
      obtain ⟨xs,l,s,h⟩ := fill _ _ _ _ bq lo hi
      exact ⟨xs,l,s,fun x hx ↦ ⟨.inr (h x hx).1,(cap _).mpr (h x hx).2⟩⟩

end MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles
