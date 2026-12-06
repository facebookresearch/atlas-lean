/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.LinearAlgebra.Matrix.SinkhornMargins

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Scaling a rectangular matrix to prescribed margins

For a finite nonnegative matrix, a positive diagonal scaling preserves the positive support.
The row and column normalization steps divide by the corresponding totals, not by the target
margins. We track the accumulated factors independently of the tables: a table can approach a
limit even when one of the accumulated factors does not approach a positive number.

See Idel, *A review of matrix scaling and Sinkhorn's normal form for matrices and positive maps*,
arXiv:1609.06349v1, Theorem 4.1.
-/

@[expose] public section

open Finset Matrix

namespace SinkhornMargins

variable {m n : ℕ}

/-- The row totals of a rectangular real matrix. -/
noncomputable def rowTotals (A : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  fun i => ∑ j, A i j

/-- The column totals of a rectangular real matrix. -/
noncomputable def colTotals (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => ∑ i, A i j

/-- A table has the prescribed row and column totals. -/
def HasMargins (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  rowTotals A = r ∧ colTotals A = c

/-- The table can attain the prescribed margins by strictly positive row and column factors. -/
def HasPositiveMarginScaling (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  ∃ (a : Fin m → ℝ) (b : Fin n → ℝ),
    (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ HasMargins (scaledTable a A b) r c

/-- The margins are feasible among nonnegative tables with exactly the same positive support. -/
def HasSameSupportMargins (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  ∃ B : Matrix (Fin m) (Fin n) ℝ,
    (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 < B i j ↔ 0 < A i j) ∧ HasMargins B r c

/-- The row and column margins on the same table have equal totals. -/
lemma HasMargins.sum_eq {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (h : HasMargins A r c) : ∑ i, r i = ∑ j, c j := by
  obtain ⟨hr, hc⟩ := h
  rw [← hr, ← hc]
  exact Finset.sum_comm

/-- Positive factors preserve precisely the positive entries of the kernel. -/
lemma scaledTable_pos_iff_of_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (i : Fin m) (j : Fin n) : 0 < scaledTable a A b i j ↔ 0 < A i j := by
  change 0 < a i * A i j * b j ↔ 0 < A i j
  constructor
  · intro h
    by_contra! hA
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (ha i).le hA) (hb j).le)) h
  · intro hA
    exact mul_pos (mul_pos (ha i) hA) (hb j)

/-- For an entrywise nonnegative kernel, feasibility by positive diagonal scaling implies
feasibility by a nonnegative table with the original positive support. -/
lemma HasPositiveMarginScaling.hasSameSupportMargins {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasPositiveMarginScaling A r c)
    (hA : ∀ i j, 0 ≤ A i j) : HasSameSupportMargins A r c := by
  obtain ⟨a, b, ha, hb, hm⟩ := h
  exact ⟨scaledTable a A b,
    fun i j => mul_nonneg (mul_nonneg (ha i).le (hA i j)) (hb j).le,
    scaledTable_pos_iff_of_pos ha hb, hm⟩

/-- Same-support feasibility forces equal total mass. -/
lemma HasSameSupportMargins.sum_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c) :
    ∑ i, r i = ∑ j, c j := by
  obtain ⟨B, -, -, hB⟩ := h
  exact hB.sum_eq

/-- If an entrywise nonnegative kernel has a feasible table on the same support with strictly
positive row and column targets, then each row and column total of the kernel is positive. -/
lemma HasSameSupportMargins.totals_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    (∀ i, 0 < rowTotals A i) ∧ (∀ j, 0 < colTotals A j) := by
  obtain ⟨B, hB, hsupport, hrow, hcol⟩ := h
  constructor
  · intro i
    have hp : ∃ j, 0 < B i j := by
      by_contra! hn
      have hz : rowTotals B i = 0 := by
        exact Finset.sum_eq_zero fun j _ => le_antisymm (hn j) (hB i j)
      exact (hr i).ne' ((congrFun hrow i).symm.trans hz)
    obtain ⟨j, hj⟩ := hp
    exact Finset.sum_pos' (fun j _ => hA i j)
      ⟨j, Finset.mem_univ j, (hsupport i j).mp hj⟩
  · intro j
    have hp : ∃ i, 0 < B i j := by
      by_contra! hn
      have hz : colTotals B j = 0 := by
        exact Finset.sum_eq_zero fun i _ => le_antisymm (hn i) (hB i j)
      exact (hc j).ne' ((congrFun hcol j).symm.trans hz)
    obtain ⟨i, hi⟩ := hp
    exact Finset.sum_pos' (fun i _ => hA i j)
      ⟨i, Finset.mem_univ i, (hsupport i j).mp hi⟩

/-- Multiply each row by the ratio of its target margin to its current total. The mathematical
step is used only when each denominator is positive. -/
noncomputable def scaleRows (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (r i / rowTotals A i) * A i j

/-- Multiply each column by the ratio of its target margin to its current total. The mathematical
step is used only when each denominator is positive. -/
noncomputable def scaleColumns (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (c j / colTotals A j) * A i j

/-- With nonzero row totals the row step attains its target. -/
lemma rowTotals_scaleRows (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (h : ∀ i, rowTotals A i ≠ 0) : rowTotals (scaleRows A r) = r := by
  funext i
  change (∑ j, (r i / rowTotals A i) * A i j) = r i
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (h i)

/-- With nonzero column totals the column step attains its target. -/
lemma colTotals_scaleColumns (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (h : ∀ j, colTotals A j ≠ 0) : colTotals (scaleColumns A c) = c := by
  funext j
  change (∑ i, (c j / colTotals A j) * A i j) = c j
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (h j)

/-- Accumulated factors start at one. Each cycle takes its row ratios from the current table and
its column ratios from the row-normalized intermediate table. -/
noncomputable def marginScalingFactors (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : ℕ → (Fin m → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 =>
    let p := marginScalingFactors A r c k
    let B := scaledTable p.1 A p.2
    (fun i => (r i / rowTotals B i) * p.1 i,
      fun j => (c j / colTotals (scaleRows B r) j) * p.2 j)

/-- The table obtained after `k` complete row-then-column cycles. -/
noncomputable def marginScalingTable (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  scaledTable (marginScalingFactors A r c k).1 A (marginScalingFactors A r c k).2

/-- The initial table is the given kernel. -/
@[simp] lemma marginScalingTable_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : marginScalingTable A r c 0 = A := by
  ext i j
  simp [marginScalingTable, marginScalingFactors, scaledTable]

/-- Updating the factors gives exactly one row step followed by one column step on the table. -/
lemma marginScalingTable_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) (k : ℕ) :
    marginScalingTable A r c (k + 1) =
      scaleColumns (scaleRows (marginScalingTable A r c k) r) c := by
  ext i j
  simp only [marginScalingTable, marginScalingFactors, scaledTable, scaleColumns, scaleRows]
  ring

/-- The alternating algorithm is defined when every division it performs has a positive
denominator. -/
def MarginScalingDefined (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ k, (∀ i, 0 < rowTotals (marginScalingTable A r c k) i) ∧
    (∀ j, 0 < colTotals (scaleRows (marginScalingTable A r c k) r) j)

private lemma scaledTable_totals_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∀ i, 0 < rowTotals (scaledTable a A b) i) ∧
      (∀ j, 0 < colTotals (scaledTable a A b) j) := by
  have hscaled : HasSameSupportMargins (scaledTable a A b) r c := by
    obtain ⟨B, hB, hs, hm⟩ := h
    exact ⟨B, hB, fun i j => (hs i j).trans (scaledTable_pos_iff_of_pos ha hb i j).symm, hm⟩
  exact hscaled.totals_pos (fun i j => mul_nonneg (mul_nonneg (ha i).le (hA i j)) (hb j).le)
    hr hc

private lemma cycle_denominators_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∀ i, 0 < rowTotals (scaledTable a A b) i) ∧
      (∀ j, 0 < colTotals (scaleRows (scaledTable a A b) r) j) := by
  have hrow := (scaledTable_totals_pos h hA hr hc ha hb).1
  let a' : Fin m → ℝ := fun i => (r i / rowTotals (scaledTable a A b) i) * a i
  have ha' (i : Fin m) : 0 < a' i := mul_pos (div_pos (hr i) (hrow i)) (ha i)
  have hstep : scaleRows (scaledTable a A b) r = scaledTable a' A b := by
    ext i j
    simp only [scaleRows, a', scaledTable]
    ring
  refine ⟨hrow, ?_⟩
  rw [hstep]
  exact (scaledTable_totals_pos h hA hr hc ha' hb).2

/-- If an entrywise nonnegative kernel has a feasible table on the same support with strictly
positive row and column targets, every accumulated row and column factor is positive. -/
lemma HasSameSupportMargins.marginScalingFactors_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) :
    (∀ i, 0 < (marginScalingFactors A r c k).1 i) ∧
      (∀ j, 0 < (marginScalingFactors A r c k).2 j) := by
  induction k with
  | zero => simp [marginScalingFactors]
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih
    obtain ⟨hrow, hcol⟩ := cycle_denominators_pos h hA hr hc ha hb
    exact ⟨fun i => mul_pos (div_pos (hr i) (hrow i)) (ha i),
      fun j => mul_pos (div_pos (hc j) (hcol j)) (hb j)⟩

/-- If an entrywise nonnegative kernel has a feasible table on the same support with strictly
positive row and column targets, all row and column normalizations have positive denominators. -/
lemma HasSameSupportMargins.marginScalingDefined {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : HasSameSupportMargins A r c)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    MarginScalingDefined A r c := by
  intro k
  obtain ⟨ha, hb⟩ := h.marginScalingFactors_pos hA hr hc k
  exact cycle_denominators_pos h hA hr hc ha hb

/-- Every completed and defined cycle attains the prescribed column margins. -/
lemma colTotals_marginScalingTable_succ {A : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ} (h : MarginScalingDefined A r c) (k : ℕ) :
    colTotals (marginScalingTable A r c (k + 1)) = c := by
  rw [marginScalingTable_succ]
  exact colTotals_scaleColumns _ _ (fun j => ((h k).2 j).ne')

open Filter Topology in
/-- Every normalization has a positive denominator, and the scaled tables and both vectors
of accumulated factors converge. All limiting row and column factors are strictly positive. -/
def MarginScalingConverges (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  MarginScalingDefined A r c ∧
    ∃ (B : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      Tendsto (marginScalingTable A r c) atTop (𝓝 B) ∧
      Tendsto (fun k => (marginScalingFactors A r c k).1) atTop (𝓝 a) ∧
      Tendsto (fun k => (marginScalingFactors A r c k).2) atTop (𝓝 b)

end SinkhornMargins
