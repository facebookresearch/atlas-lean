/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InformationTheory

/-- **Sequential allocation gives every fixed-weight binary word the same mass.**
Select a subset by scanning a sequence of positions. When $k$ selected and $j$ unselected
positions remain to be assigned, the next decision uses probabilities $k/(k+j)$ and
$j/(k+j)$ respectively. For any binary word, start these counters at its numbers of ones
and zeros. Each updated counter uses $\max\{m-1,0\}$ for an old value $m$. The product
of all branch probabilities is the reciprocal of the binomial coefficient counting subsets of
that size. In particular the arithmetic-code interval length
is independent of the order in which the selected positions occur. For the empty word it is
one, without taking any conditional step.

Source: D. J. C. MacKay, [*Information Theory, Inference, and Learning
Algorithms*](https://www.inference.org.uk/itprnn/book.pdf), online version 7.2 (March 28,
2005), §6.9, solution to Exercise 6.8, p. 128, which gives the branch rule above in other
notation: for a word of length $N$ with $K$ ones, after a prefix of length $n$ containing $k$
ones the next symbol is a one with probability $(K-k)/(N-n)$. That the product of the branch
probabilities is $1/\binom{N}{K}$ for every such word is proved here. -/
public theorem fixed_weight_sequential_code (w : List Bool) :
    let prob := List.rec (motive := fun _ : List Bool => ℕ → ℕ → ℝ) (fun _ _ => 1)
      (fun b _ f k j => if b then k / (k + j : ℝ) * f (k - 1) j
        else j / (k + j : ℝ) * f k (j - 1)) w
    prob (w.count true) (w.count false) = 1 / (w.length.choose (w.count true) : ℝ) := by
  let f := fun w => List.rec (motive := fun _ : List Bool => ℕ → ℕ → ℝ) (fun _ _ => 1)
    (fun b _ f k j => if b then k/(k+j:ℝ)*f (k-1) j else j/(k+j:ℝ)*f k (j-1)) w
  change f w _ _ = _
  have size (l : List Bool) : l.count true + l.count false = l.length := by
    induction l with
    | nil => simp
    | cons b l ih => cases b <;> simp <;> omega
  induction w with
  | nil => norm_num [f]
  | cons b w ih =>
    let n := w.length; let k := w.count true; let j := w.count false
    have len : k+j=n := size w
    have hk : k ≤ n := by omega
    have ch : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
    cases b
    · change (↑((false::w).count false):ℝ)/(_+_)*f w _ _ = _
      simp only [List.count_cons,beq_self_eq_true,ite_true,Nat.add_sub_cancel,List.length_cons]
      change ((j+1:ℕ):ℝ)/(k+(j+1:ℕ):ℝ)*f w k j=1/((n+1).choose k:ℝ)
      have id : (n.choose k:ℝ)*(n+1)=((n+1).choose k:ℝ)*(j+1) := by
        have eq := Nat.choose_mul_succ_eq n k; rw [show n+1-k=j+1 by omega] at eq; exact_mod_cast eq
      have eqn : (k:ℝ)+j=n := by exact_mod_cast len
      have cn : 0 < ((n+1).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n+1)
      rw [ih]; change _*(1/(n.choose k:ℝ))=_; push_cast; field_simp [cn.ne',ch.ne']; nlinarith [id]
    · change (↑((true::w).count true):ℝ)/(_+_)*f w _ _ = _
      simp only [List.count_cons,beq_self_eq_true,ite_true,Nat.add_sub_cancel,List.length_cons]
      change ((k+1:ℕ):ℝ)/((k+1:ℕ)+j:ℝ)*f w k j=1/((n+1).choose (k+1):ℝ)
      have id : (n+1:ℝ)*(n.choose k:ℝ)=((n+1).choose (k+1):ℝ)*(k+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      have eqn : (k:ℝ)+j=n := by exact_mod_cast len
      have cn : 0 < ((n+1).choose (k+1):ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ n+1)
      rw [ih]; change _*(1/(n.choose k:ℝ))=_; push_cast; field_simp [cn.ne',ch.ne']; nlinarith [id]

end InformationTheory
