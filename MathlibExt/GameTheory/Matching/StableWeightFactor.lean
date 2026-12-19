/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Efficiency of stable matchings under shared pair weights -/

@[expose] public section
namespace MathlibExt.GameTheory.StableWeightFactor

open Finset
variable {I : Type*} [Fintype I]

/-- **No pair strictly improves on both assigned weights.** Buyers and partners have equally
many labels. Each side ranks a potential pair by its common real score. Under a perfect
matching $σ$, the two incumbents of pair $(i,j)$ have scores $w_{i,σ(i)}$ and
$w_{σ^{-1}(j),j}$. Stability excludes simultaneous strict improvement, allowing ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.3.1 and Exercise 10.5, p. 189, use common pair
scores. The weak-stability convention in the presence of equal scores is specified here. -/
def Stable (w : I → I → ℝ) (σ : Equiv.Perm I) :=
  ∀ i j, w i j ≤ max (w i (σ i)) (w (σ.symm j) j)

/-- **Endpoint-overlap bound for any rival perfect assignment.** Given nonnegative real
pair scores in a finite balanced market, let $σ$ be a stable perfect matching and $τ$ any
perfect matching. Add to each rival edge's weight the smaller of its two endpoints' incumbent
weights. The resulting sum is at most twice the stable matching's weight; dropping those
nonnegative overlap terms yields the factor two, regardless of ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.5, p. 189, asks why a greedy stable
matching need not maximize weight. The overlap and welfare bounds are proved here. -/
theorem overlap_bound (w : I → I → ℝ) (σ τ : Equiv.Perm I) (hw : ∀ i j, 0 ≤ w i j)
    (hs : Stable w σ) :
    let W := fun π : Equiv.Perm I => ∑ i, w i (π i)
    let O := ∑ i, min (w i (σ i)) (w (σ.symm (τ i)) (τ i))
    W τ + O ≤ 2 * W σ ∧ W τ ≤ 2 * W σ := by
  intro W O
  have each (i : I) : w i (τ i) + min (w i (σ i)) (w (σ.symm (τ i)) (τ i)) ≤
      w i (σ i) + w (σ.symm (τ i)) (τ i) := by
    have h := hs i (τ i); rcases le_total (w i (σ i)) (w (σ.symm (τ i)) (τ i)) with le|le
    · rw [min_eq_left le]; rw [max_eq_right le] at h; linarith
    · rw [min_eq_right le]; rw [max_eq_left le] at h; linarith
  have perm : (∑ i, w (σ.symm (τ i)) (τ i)) = W σ := by
    calc
      _ = ∑ j, w (σ.symm j) j := Equiv.sum_comp τ (fun j => w (σ.symm j) j)
      _ = ∑ i, w i (σ i) := by simpa using Equiv.sum_comp σ.symm (fun i => w i (σ i))
  have h := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib, sum_add_distrib, perm] at h
  change W τ + O ≤ W σ + W σ at h
  have nn : 0 ≤ O := sum_nonneg fun i _ => le_min (hw ..) (hw ..)
  exact ⟨by linarith, by linarith⟩

/-- **Sharpness even when every incident ranking is strict.** For every real factor $c<2$,
some two-by-two shared nonnegative score table has distinct scores along each row and column,
a stable diagonal matching, and an alternative worth more than $c$ times that matching.
Thus ties are not the reason for the loss of efficiency.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.5, p. 189, asks about failure of
welfare maximization. Sharp examples for all factors below two are constructed here. -/
theorem sharp (c : ℝ) (hc : c < 2) : ∃ w : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ w i j) ∧
    (∀ i, w i 0 ≠ w i 1) ∧ (∀ j, w 0 j ≠ w 1 j) ∧ Stable w (Equiv.refl _) ∧
    c * (∑ i, w i i) < ∑ i, w i ((Equiv.swap 0 1) i) := by
  let e := min 1 ((2 - c) / 4)
  have pos : 0 < e := lt_min (by norm_num) (by linarith)
  have small : e ≤ (2 - c) / 4 := min_le_right ..
  let w := fun i j : Fin 2 => if i=j then (if i=0 then 1 + e else 0) else 1
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [w]; linarith
  · intro i; fin_cases i <;> norm_num [w]; linarith
  · intro j; fin_cases j <;> norm_num [w]; linarith
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [w, le_max_iff] <;> linarith
  · norm_num [Fin.sum_univ_two, w]; nlinarith [mul_pos (sub_pos.mpr hc) pos]

end MathlibExt.GameTheory.StableWeightFactor
