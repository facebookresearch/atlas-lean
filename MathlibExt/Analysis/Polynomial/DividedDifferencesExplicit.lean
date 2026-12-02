/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Polynomial.DividedDifferences

/-!
# Explicit formula for divided differences

Mathlib's finite-set coefficient formula turns a divided difference into a sum of sampled
values, with a product of pairwise node differences in each denominator. For a prefix, the
sum and products only use that prefix. The last divided difference uses all the nodes and
is invariant under a permutation of the nodes.

## References

* Doron Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf),
  January 4, 2021, §3.5, item 3, formula (3.22), and the observation in §3.7 about node order.
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Lagrange

/-- The divided difference at index `j` is the weighted sum of the values on `Iic j`.
The weight of `f (x i)` is the reciprocal of the product of `x i - x k` over the other
indices `k` in that prefix. -/
theorem dividedDifferences_eq_sum_Iic {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) (j : Fin (n + 1)) :
    (dividedDifferences x hx f).val j =
      ∑ i ∈ Iic j, f (x i) / ∏ k ∈ (Iic j).erase i, (x i - x k) := by
  let Q := interpolate (Iic j) x (f ∘ x)
  have hinj : Set.InjOn x (Iic j : Set (Fin (n + 1))) := hx.injOn
  have hd : Q.degree < #(Iic j) := degree_interpolate_lt (f ∘ x) hinj
  have hle : Q.degree ≤ (j.val : WithBot ℕ) := by
    simpa only [Fin.card_Iic, Nat.add_sub_cancel, Nat.cast_withBot] using
      degree_interpolate_le (f ∘ x) hinj
  have heval {i : Fin (n + 1)} (hi : i ∈ Iic j) : Q.eval (x i) = f (x i) :=
    eval_interpolate_at_node (f ∘ x) hinj hi
  calc
    _ = Q.coeff j.val := (dividedDifferences x hx f).property.1 j Q hle
      (fun _ hi ↦ heval (mem_Iic.mpr hi))
    _ = _ := by
      have h := coeff_eq_sum hinj hd
      rw [Fin.card_Iic, Nat.add_sub_cancel] at h
      refine h.trans (sum_congr rfl ?_)
      intro i hi
      rw [heval hi]

/-- **Explicit formula for divided differences.** The final divided difference of distinct
nodes is the sum of the sampled values divided by the products of node differences. -/
theorem dividedDifferences_last_eq_sum {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    (dividedDifferences x hx f).val (Fin.last n) =
      ∑ i, f (x i) / ∏ k ∈ (univ : Finset (Fin (n + 1))).erase i, (x i - x k) := by
  simpa only [← Fin.top_eq_last, Iic_top] using dividedDifferences_eq_sum_Iic x hx f (Fin.last n)

/-- Reordering all nodes does not change their final divided difference. The interpolating
polynomial of degree at most `n` agrees with the same values in either order. -/
theorem dividedDifferences_last_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) (e : Equiv.Perm (Fin (n + 1))) :
    (dividedDifferences (x ∘ e) (hx.comp e.injective) f).val (Fin.last n) =
      (dividedDifferences x hx f).val (Fin.last n) := by
  let Q := interpolate univ x (f ∘ x)
  have hinj : Set.InjOn x (univ : Finset (Fin (n + 1))) := hx.injOn
  have hle : Q.degree ≤ ((Fin.last n).val : WithBot ℕ) := by
    simpa only [Fin.val_last, card_univ, Fintype.card_fin, Nat.add_sub_cancel,
      Nat.cast_withBot] using degree_interpolate_le (f ∘ x) hinj
  have heval (i : Fin (n + 1)) : Q.eval (x i) = f (x i) :=
    eval_interpolate_at_node (f ∘ x) hinj (mem_univ i)
  exact ((dividedDifferences (x ∘ e) (hx.comp e.injective) f).property.1 _ Q hle
    (fun i _ ↦ heval (e i))).trans
      (((dividedDifferences x hx f).property.1 _ Q hle (fun i _ ↦ heval i)).symm)

end Lagrange
