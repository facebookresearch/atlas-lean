/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! # Coherent nearest rounding of cumulative input masses -/

@[expose] public section
namespace RoundedCuts

/-- **Round a cumulative integer mass to a ticket count on a positive grid.**
Each ticket represents $g$ original units. Add half a grid unit before division; for an
even grid this settles exact ties upward. No normalization of the individual cells is
performed before taking cumulative differences.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1, polynomial-time computable distributions, equations (4)–(5), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This applies a finite grid to the
cumulative probabilities in the source. -/
def cut (g x : Nat) := (x+g/2)/g

/-- **Issue the truncated difference of consecutive rounded ticket cuts to an ordered outcome.**
The input table $F$ gives cumulative mass after each prefix, and outcome $i$ receives
$\mathrm{cut}_g(F(i+1))-\mathrm{cut}_g(F(i))$, a truncated subtraction in $\mathbb N$ that is
zero when the cut decreases. The theorem below shows that for nondecreasing tables these
differences telescope.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1, polynomial-time computable distributions, equations (4)–(5), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source obtains each point mass by
differencing two cumulative values. -/
def tickets (g : Nat) (F : Nat → Nat) (i : Nat) := cut g (F (i+1))-cut g (F i)

/-- **One coherent allocation is nearest at every cumulative cut at once.**
Assume a nondecreasing cumulative table starting at zero, with total a multiple of the
unit ticket mass. All its rounded cuts are monotone, the ticket counts conserve that total,
and the error of each prefix is at most half a unit and no greater than for any competing
integer cut. This is a finite ticket statement, not an algorithmic result for real CDFs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1, polynomial-time computable distributions, equations (4)–(5), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The monotone rounding and pointwise
optimality are proved here for integer cumulative masses, beyond the book's observation about
cumulative differences. -/
theorem optimal (g n m : Nat) (F : Nat → Nat) (pos : 0 < g) (mono : Monotone F)
    (zero : F 0 = 0) (last : F n = g * m) :
    Monotone (fun i => cut g (F i)) ∧
    (∀ j, (∑ i ∈ Finset.range j, tickets g F i)=cut g (F j)) ∧
    (∑ i ∈ Finset.range n, tickets g F i)=m ∧
    ∀ j, 2*Nat.dist (F j) (g*cut g (F j)) ≤ g ∧
      ∀ k, Nat.dist (F j) (g*cut g (F j)) ≤ Nat.dist (F j) (g*k) := by
  have mid (x : Nat) : 2*Nat.dist x (g*cut g x) ≤ g := by
    have e := Nat.mod_add_div (x+g/2) g; have rem := Nat.mod_lt (x+g/2) pos
    dsimp [cut,Nat.dist]; omega
  have best (x k : Nat) : Nat.dist x (g*cut g x) ≤ Nat.dist x (g*k) := by
    have near := mid x; by_cases eq : k=cut g x
    · simp [eq]
    · have sep : g ≤ Nat.dist (g*cut g x) (g*k) := by
        rcases lt_or_gt_of_ne eq with lo|hi
        · have h := Nat.mul_le_mul_left g (show k+1 ≤ cut g x by omega)
          simp only [Nat.mul_add,Nat.mul_one] at h; dsimp [Nat.dist]; omega
        · have h := Nat.mul_le_mul_left g (show cut g x+1 ≤ k by omega)
          simp only [Nat.mul_add,Nat.mul_one] at h; dsimp [Nat.dist]; omega
      have tri := Nat.dist.triangle_inequality (g*cut g x) x (g*k)
      rw [Nat.dist_comm (g*cut g x) x] at tri; omega
  have mc : Monotone (fun i => cut g (F i)) := fun _ _ h =>
    Nat.div_le_div_right (Nat.add_le_add_right (mono h) _)
  have z : cut g (F 0)=0 := by simp [zero,cut,Nat.div_eq_of_lt (by omega : g/2<g)]
  have endcut : cut g (F n)=m := by
    rw [cut,last,Nat.add_comm (g*m),Nat.add_mul_div_left _ _ pos]
    simp [Nat.div_eq_of_lt (by omega : g/2<g)]
  have sum (j : Nat) : (∑ i ∈ Finset.range j,tickets g F i)=cut g (F j) := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [Finset.sum_range_succ,ih,tickets]
      have h : cut g (F j)≤cut g (F (j+1)) := mc (Nat.le_succ j); omega
  exact ⟨mc,sum,(sum n).trans endcut,fun j => ⟨mid _,best _⟩⟩

end RoundedCuts
