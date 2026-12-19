/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics
open Finset

/-- **A signed cycle realizes precisely the defect patterns of the required parity.**
The cycle is indexed: a binary assignment is a closed sequence of $n+1$ vertex bits
$x_0,\dots,x_n$ in the two-element field with $x_0=x_n$, and edge $i$ (for $i<n$) joins
positions $i$ and $i+1$ and carries its own label $b_i$ and its own penalty $w_i\ge0$. Thus for
$n=1$ the single edge is a loop, and for $n=2$ the two edges join the same two vertices but are
labelled and penalised independently. The defect on edge $i$ is $x_{i+1}-x_i-b_i$. A pattern
$d$ of defects occurs for some closed sequence exactly when $\sum_i d_i=\sum_i b_i$. For a
supplied edge $j$ of minimum penalty (so $n\ge1$), the least total penalty of the defective
edges is $0$ if $\sum_i b_i=0$ and $w_j$ otherwise.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.35(a), p. 379, which asks for the Boolean optimum on one
four-cycle with three equalities and one inequality. The image of the defect map and the minimum
penalty for arbitrary binary edge labels and nonnegative weights on a cycle of any positive
length are proved here; no SDP claim is made. -/
theorem signed_cycle_defect_patterns {n : ℕ} (b : Fin n → ZMod 2) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : Fin n) (least : ∀ i, w j ≤ w i) :
    let defect := fun (x : Fin (n+1) → ZMod 2) i => x i.succ - x i.castSucc - b i
    let cost := fun d : Fin n → ZMod 2 => ∑ i, if d i = 0 then 0 else w i
    (∀ d : Fin n → ZMod 2, (∃ x, x 0 = x (Fin.last n) ∧ defect x = d) ↔
      ∑ i, d i = ∑ i, b i) ∧
      IsLeast {c : ℝ | ∃ x, x 0 = x (Fin.last n) ∧ c = cost (defect x)}
        (if (∑ i, b i) = 0 then 0 else w j) := by
  classical
  intro defect cost
  have neg (t : ZMod 2) : -t = t := ZMod.neg_eq_self_mod_two t
  have image (d : Fin n → ZMod 2) : (∃ x, x 0 = x (Fin.last n) ∧ defect x = d) ↔
      ∑ i, d i = ∑ i, b i := by
    constructor
    · rintro ⟨x,closed,rfl⟩
      have t := Fin.sum_univ_castSucc x
      rw [Fin.sum_univ_succ x,closed] at t
      have tel : (∑ i : Fin n, x i.succ) = ∑ i : Fin n, x i.castSucc := by linear_combination t
      dsimp only [defect]; rw [sum_sub_distrib,sum_sub_distrib,tel,sub_self,zero_sub,neg]
    · intro parity
      let z i := d i + b i
      let x := fun k : Fin (n+1) => ∑ i : Fin n, if i.val < k.val then z i else 0
      have sumz : (∑ i,z i) = 0 := by
        dsimp [z]; rw [sum_add_distrib,parity,← neg_eq_iff_add_eq_zero]; exact neg _
      have closed : x 0 = x (Fin.last n) := by simpa [x,Fin.isLt] using sumz.symm
      refine ⟨x,closed,funext fun i => ?_⟩
      have split k : (if k.val < i.val + 1 then z k else 0) =
          (if k = i then z i else 0) + (if k.val < i.val then z k else 0) := by
        by_cases eq : k=i
        · subst k; simp
        · have ne : k.val ≠ i.val := fun h => eq (Fin.ext h)
          by_cases lt : k.val < i.val <;>
            simp [eq,lt,show (k.val < i.val+1) ↔ k.val < i.val by omega]
      dsimp only [defect,x,Fin.val_succ,Fin.val_castSucc]; simp_rw [split,sum_add_distrib]
      simp [z]
  refine ⟨image, ?_⟩
  let d := fun i => if i = j then ∑ k, b k else 0
  obtain ⟨x, closed, matchD⟩ := (image d).mpr (by simp [d])
  refine ⟨⟨x,closed,?_⟩,?_⟩
  · rw [matchD]; dsimp only [cost,d]; by_cases zero : (∑ i, b i) = 0 <;> simp [zero]
  · rintro _ ⟨y,closed,rfl⟩
    have nn i : 0 ≤ (if defect y i = 0 then 0 else w i) := by split <;> first | rfl | exact hw i
    split_ifs with z
    · exact sum_nonneg fun i _ => nn i
    · obtain ⟨k,hk⟩ : ∃ k, defect y k ≠ 0 := by
        by_contra! all; apply z; rw [← (image (defect y)).mp ⟨y,closed,rfl⟩]; simp [all]
      have h := single_le_sum (s := univ) (fun i _ => nn i) (mem_univ k)
      exact (least k).trans (by simpa [hk,cost] using h)

end MathlibExt.Combinatorics
