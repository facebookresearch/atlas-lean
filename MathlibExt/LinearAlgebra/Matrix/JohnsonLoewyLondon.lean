/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Johnson–Loewy–London trace inequalities

Equal-weight Jensen bounds a power of the diagonal sum. The constant cyclic walks contribute
the sum of the diagonal powers to the trace of the matrix power. Strict convexity and
nonnegativity of every walk weight characterize equality in these two steps separately.
-/

public section

namespace Matrix
namespace TracePowers

open Finset

variable {ι : Type*} [Fintype ι]

private lemma diagonal_mean [Nonempty ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (m : ℕ) :
    let n : ℝ := Fintype.card ι
    (∑ i, d i) ^ (m + 2) ≤ n ^ (m + 1) * ∑ i, d i ^ (m + 2) ∧
    ((∑ i, d i) ^ (m + 2) = n ^ (m + 1) * ∑ i, d i ^ (m + 2) ↔ ∀ i j, d i = d j) := by
  intro n
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have cv := strictConvexOn_pow (show 2 ≤ m + 2 by omega)
  let w : ι → ℝ := fun _ ↦ n⁻¹
  have pos (i : ι) : 0 < w i := inv_pos.mpr hn
  have total : ∑ i, w i = 1 := by simp [w, n, hn.ne']
  have jensen := cv.convexOn.map_sum_le (fun i _ ↦ (pos i).le) total (fun i _ ↦ hd i)
  have equal := cv.map_sum_eq_iff_of_pos (fun i _ ↦ pos i) total (fun i _ ↦ hd i)
  simp only [w, smul_eq_mul, ← mul_sum, mul_pow, inv_pow] at jensen equal
  have factor : n ^ (m + 2) * n⁻¹ = n ^ (m + 1) := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  have nz : 0 < n ^ (m + 2) := pow_pos hn _
  constructor
  · have h := mul_le_mul_of_nonneg_left jensen nz.le
    simpa only [← mul_assoc, mul_inv_cancel₀ nz.ne', one_mul, factor] using h
  · constructor
    · intro h i j; apply equal.mp _ (mem_univ i) (mem_univ j)
      apply mul_left_cancel₀ nz.ne'
      simpa only [← mul_assoc, mul_inv_cancel₀ nz.ne', one_mul, factor] using h
    · intro h
      have e := equal.mpr (fun i _ j _ ↦ h i j)
      simpa only [← mul_assoc, mul_inv_cancel₀ nz.ne', one_mul, factor] using
        congrArg (fun z ↦ n ^ (m + 2) * z) e

private lemma cyclic [DecidableEq ι] {m : ℕ} [NeZero m] (B : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ B i j) :
    (∑ i, B i i ^ m) ≤ (B ^ m).trace ∧
    ((∑ i, B i i ^ m) = (B ^ m).trace ↔
      ∀ f : Fin m → ι, (∀ j, 0 < B (f j) (f (j + 1))) → ∃ i, ∀ j, f j = i) := by
  classical
  let wt (f : Fin m → ι) := ∏ j, B (f j) (f (j + 1))
  let c (i : ι) : Fin m → ι := fun _ ↦ i
  let S := univ.image c
  have inj : Function.Injective c := fun i j eq ↦ congrFun eq 0
  have weight (i : ι) : wt (c i) = B i i ^ m := by simp [wt, c]
  have diag : ∑ f ∈ S, wt f = ∑ i, B i i ^ m := by rw [sum_image inj.injOn]; simp_rw [weight]
  have mem (f : Fin m → ι) : f ∈ S ↔ ∃ i, ∀ j, f j = i := by
    constructor
    · intro hf; obtain ⟨i, _, rfl⟩ := mem_image.mp hf; exact ⟨i, fun _ ↦ rfl⟩
    · rintro ⟨i, hi⟩; exact mem_image.mpr ⟨i, mem_univ _, (funext hi).symm⟩
  have nonneg (f) : 0 ≤ wt f := prod_nonneg fun _ _ ↦ hn _ _
  have split : ∑ f ∈ univ \ S, wt f + ∑ i, B i i ^ m = (B ^ m).trace := by
    rw [← diag, sum_sdiff (subset_univ _), trace_pow_eq_sum_prod_cyclic]
  have rest : 0 ≤ ∑ f ∈ univ \ S, wt f := sum_nonneg fun f _ ↦ nonneg f
  refine ⟨by linarith, ?_⟩
  constructor
  · intro eq f hf
    apply (mem f).mp; by_contra no
    have pos := prod_pos (s := univ) (fun j _ ↦ hf j)
    have hle := single_le_sum (f := wt) (fun g _ ↦ nonneg g) (mem_sdiff.mpr ⟨mem_univ _, no⟩)
    have : 0 < wt f := pos; linarith
  · intro h
    have z : ∑ f ∈ univ \ S, wt f = 0 := by
      apply sum_eq_zero; intro f hf; by_contra nz
      have pos : ∀ j, 0 < B (f j) (f (j + 1)) := by
        intro j; by_contra! nope
        have e := le_antisymm nope (hn _ _)
        exact nz (prod_eq_zero (mem_univ j) e)
      exact (mem_sdiff.mp hf).2 ((mem f).mpr (h f pos))
    linarith

end TracePowers

open TracePowers Finset in
/-- **Johnson–Loewy–London trace inequality.** For an entrywise nonnegative real matrix $A$
of order $n$, put $s_k=\operatorname{tr}(A^k)$. Then $s_k^m\le n^{m-1}s_{km}$ for
$k\ge0$ and $m\ge1$.

Source: stated in T. J. Laffey and E. Meehan, *A refinement of an inequality of Johnson,
Loewy and London on nonnegative matrices and some applications*, Electron. J. Linear Algebra
3 (1998), 119–128, [DOI](https://doi.org/10.13001/1081-3810.1018),
[publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/37/37), §1, (JLL),
p. 119, for positive $k,m$, crediting Loewy–London [10] and Johnson [5] independently
(originals not read). The empty matrix and $k=0$ cases are derived here. -/
theorem trace_pow_le_card_pow_mul_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j) (k m : ℕ) (hm : 0 < m) :
    (A ^ k).trace ^ m ≤ (Fintype.card ι : ℝ) ^ (m - 1) * (A ^ (k * m)).trace := by
  cases m with
  | zero => omega
  | succ m => cases m with
    | zero => simp
    | succ m =>
      rcases isEmpty_or_nonempty ι with e | e
      · exact le_of_eq (by simp [Matrix.trace])
      let B := A ^ k
      have nn := pow_apply_nonneg hn k
      have h := (diagonal_mean (fun i ↦ B i i) (fun i ↦ nn i i) m).1
      rw [pow_mul]
      exact h.trans (mul_le_mul_of_nonneg_left (cyclic B nn (m := m + 2)).1 (by positivity))

open TracePowers Finset in
/-- **Equality in the Johnson–Loewy–London trace inequality.** Put $B=A^k$ for an entrywise
nonnegative real matrix $A$ of order $n$. For $m\ge2$, equality
$\operatorname{tr}(B)^m=n^{m-1}\operatorname{tr}(B^m)$ holds exactly when all diagonal
entries of $B$ are equal and every positive-weight closed walk of length $m$ in $B$ stays at
one vertex. The cyclic word $f$ represents a walk whose last edge returns to its first vertex.

Source: derived here. T. J. Laffey and E. Meehan, *A refinement of an inequality of Johnson,
Loewy and London on nonnegative matrices and some applications*, Electron. J. Linear Algebra
3 (1998), 119–128, [DOI](https://doi.org/10.13001/1081-3810.1018),
[publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/37/37), §1 p. 119,
give the scalar $A^k$ case as an example of equality, not this characterization. -/
theorem trace_pow_eq_card_pow_mul_trace_pow_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j) (k m : ℕ) :
    let B := A ^ k
    B.trace ^ (m + 2) = (Fintype.card ι : ℝ) ^ (m + 1) * (A ^ (k * (m + 2))).trace ↔
      (∀ i j, B i i = B j j) ∧ ∀ f : Fin (m + 2) → ι,
        (∀ j, 0 < B (f j) (f (j + 1))) → ∃ i, ∀ j, f j = i := by
  intro B
  rcases isEmpty_or_nonempty ι with e | e
  · simp [Matrix.trace]
  have nn := pow_apply_nonneg hn k
  have ⟨le, eql⟩ := diagonal_mean (fun i ↦ B i i) (fun i ↦ nn i i) m
  have ⟨walk, eqw⟩ := cyclic (m := m + 2) B nn
  have pos : 0 < (Fintype.card ι : ℝ) ^ (m + 1) := by positivity
  rw [pow_mul]; change _ = _ * (B ^ (m + 2)).trace ↔ _
  constructor
  · intro eq
    have l := mul_le_mul_of_nonneg_left walk pos.le
    have e : (∑ i, B i i) ^ (m + 2) = _ := le_antisymm le (eq ▸ l.ge)
    refine ⟨eql.mp e, eqw.mp ?_⟩
    apply mul_left_cancel₀ pos.ne'; exact e.symm.trans eq
  · rintro ⟨a, b⟩
    exact (eql.mpr a).trans (congrArg ((Fintype.card ι : ℝ) ^ (m + 1) * ·) (eqw.mpr b))

end Matrix
