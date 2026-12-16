/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.TimeSeries.ReflectedWalk
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The signed local similarity score

For two real series, consider all contiguous products along a common lag diagonal. At each
endpoint the greatest suffix sum (allowing the empty suffix) is the reflected endpoint; negating
one series gives the greatest negative suffix sum in magnitude. The signed statistic compares
the two window maxima and is zero on a tie. Boole's inequality needs no independent cells.

Source: Durno, Hanson, Konwar and Hallam, *Expanding the boundaries of local similarity
analysis*, BMC Genomics 14 (Suppl 1) (2013), S3, Lemmas 1–2 and Theorems 3–4,
DOI: 10.1186/1471-2164-14-S1-S3. Lemma 1's event equality is restricted here to unequal peaks.
The statistic is that of Ruan et al., *Local similarity analysis reveals unique associations
among marine bacterioplankton species and environmental factors*, Bioinformatics 22 (2006),
2532–2538.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.LocalSimilarity

/-- The zero-based sample pairs in a square of side `n` separated by at most `D` steps. -/
def lagWindow (n D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n).product (Finset.range n)).filter fun k =>
    k.1 ≤ k.2 + D ∧ k.2 ≤ k.1 + D

@[simp] theorem mem_lagWindow {n D i j : ℕ} :
    (i, j) ∈ lagWindow n D ↔ (i < n ∧ j < n) ∧ i ≤ j + D ∧ j ≤ i + D := by
  simp [lagWindow]

/-- A positive sample length always admits the zero-lag pair `(0, 0)`. -/
theorem lagWindow_nonempty {n : ℕ} (hn : 0 < n) (D : ℕ) : (lagWindow n D).Nonempty :=
  ⟨(0, 0), mem_lagWindow.mpr ⟨⟨hn, hn⟩, by omega, by omega⟩⟩

private theorem card_window_succ (n D : ℕ) :
    (lagWindow (n + 1) D).card = (lagWindow n D).card + 1 + 2 * min n D := by
  -- Add the last row and the last column, counting their common corner only in the row.
  let row := ({n} : Finset ℕ) ×ˢ Finset.Ico (n - D) (n + 1)
  let col := Finset.Ico (n - D) n ×ˢ ({n} : Finset ℕ)
  have mem_row (i j : ℕ) : (i, j) ∈ row ↔ i = n ∧ n - D ≤ j ∧ j < n + 1 := by
    simp only [row, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
  have mem_col (i j : ℕ) : (i, j) ∈ col ↔ (n - D ≤ i ∧ i < n) ∧ j = n := by
    simp only [col, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
  have he : lagWindow (n + 1) D = (lagWindow n D ∪ row) ∪ col := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_lagWindow, mem_row, mem_col]
    omega
  have hr : Disjoint (lagWindow n D) row := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ ha hb
    exact (mem_lagWindow.mp ha).1.1.ne ((mem_row i j).mp hb).1
  have hc : Disjoint (lagWindow n D ∪ row) col := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ ha hb
    obtain ⟨⟨_, hi⟩, hj⟩ := (mem_col i j).mp hb
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_lagWindow.mp h).1.2.ne hj
    · exact hi.ne ((mem_row i j).mp h).1
  have cr : row.card = n + 1 - (n - D) := by
    simp only [row, Finset.card_product, Finset.card_singleton, Nat.card_Ico, one_mul]
  have cc : col.card = n - (n - D) := by
    simp only [col, Finset.card_product, Finset.card_singleton, Nat.card_Ico, mul_one]
  rw [he, Finset.card_union_of_disjoint hc, Finset.card_union_of_disjoint hr, cr, cc]
  omega

/-- The window has `n * n - (n - D) * (n - D - 1)` cells: the omitted cells form two
triangles. Both differences in the formula are natural subtractions: the omitted count is zero
as soon as `D ≥ n - 1`, even for `D > n`. -/
theorem card_lagWindow (n D : ℕ) :
    (lagWindow n D).card = n * n - (n - D) * (n - D - 1) := by
  suffices h : (lagWindow n D).card + (n - D) * (n - D - 1) = n * n by omega
  induction n with
  | zero => simp [lagWindow]
  | succ n ih =>
    rw [card_window_succ]
    by_cases h : D < n
    · let k := n - D - 1
      have hk : n = D + k + 1 := by dsimp [k]; omega
      have h₁ : n - D = k + 1 := by omega
      have h₂ : n + 1 - D = k + 2 := by omega
      rw [h₁, show k + 1 - 1 = k by omega] at ih
      rw [min_eq_right h.le, h₂, show k + 2 - 1 = k + 1 by omega]
      calc
        _ = ((lagWindow n D).card + (k + 1) * k) + (2 * n + 1) := by rw [hk]; ring
        _ = _ := by rw [ih]; ring
    · have h₁ : n - D = 0 := by omega
      have h₂ : n + 1 - D - 1 = 0 := by omega
      simp only [h₁, zero_mul, add_zero] at ih
      rw [min_eq_left (by omega : n ≤ D), h₂, mul_zero, add_zero, ih]
      ring

/-- `diagonalProduct X Y a b k = X (a + k) * Y (b + k)`, the product at position `k` on the
diagonal starting at sample indices `(a,b)`. -/
noncomputable def diagonalProduct (X Y : ℕ → ℝ) (a b k : ℕ) : ℝ := X (a + k) * Y (b + k)

/-- The reflected endpoint `W_m` of the first `m` products `z_k = diagonalProduct X Y a b k` on
the diagonal starting at `(a,b)`: `W_0 = 0` and `W_{k+1} = max 0 (W_k + z_k)`. -/
noncomputable def diagonalEndpointFrom (X Y : ℕ → ℝ) (a b m : ℕ) : ℝ :=
  ReflectedWalk.endpoint (List.ofFn fun k : Fin m => diagonalProduct X Y a b k)

private theorem diagonalEndpointFrom_succ (X Y : ℕ → ℝ) (a b m : ℕ) :
    diagonalEndpointFrom X Y a b (m + 1) =
      max 0 (diagonalEndpointFrom X Y a b m + diagonalProduct X Y a b m) := by
  simp only [diagonalEndpointFrom, List.ofFn_succ_last, ReflectedWalk.endpoint_concat,
    Fin.val_castSucc, Fin.val_last]

/-- `cell X Y i j = diagonalEndpointFrom X Y (i - j) (j - i) (min i j)` (natural subtraction):
the positive reflected endpoint for prefixes of lengths `i` and `j`. The first increment
has indices `(i - j, j - i)` and the last, when both prefixes are nonempty, `(i - 1, j - 1)`.
The negative endpoint is `cell (-X) Y i j`. -/
noncomputable def cell (X Y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  diagonalEndpointFrom X Y (i - j) (j - i) (min i j)

@[simp] theorem cell_zero_left (X Y : ℕ → ℝ) (j : ℕ) : cell X Y 0 j = 0 := by
  simp [cell, diagonalEndpointFrom]

@[simp] theorem cell_zero_right (X Y : ℕ → ℝ) (i : ℕ) : cell X Y i 0 = 0 := by
  simp [cell, diagonalEndpointFrom]

/-- `cell X Y (i + 1) (j + 1) = max 0 (cell X Y i j + X i * Y j)`: moving one step down a
diagonal adds the newest product before reflection at zero. -/
theorem cell_succ_succ (X Y : ℕ → ℝ) (i j : ℕ) :
    cell X Y (i + 1) (j + 1) = max 0 (cell X Y i j + X i * Y j) := by
  have hm : min (i + 1) (j + 1) = min i j + 1 := by omega
  have shift (a b : ℕ) : a + 1 - (b + 1) = a - b := by omega
  simp only [cell, shift, hm, diagonalEndpointFrom_succ, diagonalProduct,
    show i - j + min i j = i by omega, show j - i + min i j = j by omega]

/-- `cell (-X) Y (i + 1) (j + 1) = max 0 (cell (-X) Y i j - X i * Y j)`: the same recursion
on the negated first series subtracts the newest product. -/
theorem neg_cell_succ_succ (X Y : ℕ → ℝ) (i j : ℕ) :
    cell (-X) Y (i + 1) (j + 1) = max 0 (cell (-X) Y i j - X i * Y j) := by
  simp only [cell_succ_succ, Pi.neg_apply, neg_mul, sub_eq_add_neg]

/-- If the products on this diagonal are iid, the endpoint has the law of the maximum
of its forward partial sums (Durno et al., Lemma 2). Independence between different diagonals is
unnecessary. -/
theorem identDistrib_cell_prefixMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X Y : Ω → ℕ → ℝ) (i j : ℕ) :
    let Z (k : Fin (min i j)) (ω : Ω) := diagonalProduct (X ω) (Y ω) (i - j) (j - i) k
    iIndepFun Z μ → (∀ k l, IdentDistrib (Z k) (Z l) μ μ) →
      IdentDistrib (fun ω => cell (X ω) (Y ω) i j)
        (fun ω => ReflectedWalk.prefixMax (List.ofFn fun k => Z k ω)) μ μ := by
  dsimp only
  intro hIndep hLaw
  exact ReflectedWalk.identDistrib_endpoint_prefixMax _ hIndep hLaw

/-- The greatest positive endpoint in the window. Sample indices start at zero, so cell
`(i,j)` of the window uses prefixes of lengths `i+1` and `j+1`. -/
noncomputable def peak {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) : ℝ :=
  (lagWindow n D).sup' (lagWindow_nonempty hn D) fun k => cell X Y (k.1 + 1) (k.2 + 1)

private theorem peak_nonneg {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) :
    0 ≤ peak hn D X Y := by
  obtain ⟨k, hk⟩ := lagWindow_nonempty hn D
  exact (show 0 ≤ cell X Y (k.1 + 1) (k.2 + 1) by rw [cell_succ_succ]; exact le_max_left _ _).trans
    (Finset.le_sup' (fun z : ℕ × ℕ => cell X Y (z.1 + 1) (z.2 + 1)) hk)

/-- `score hn D X Y = Real.sign (P - N) * (max P N / n)` with `P = peak hn D X Y` and
`N = peak hn D (-X) Y`: the sign of the difference of the positive and negative peaks times
their larger value divided by the sample length. A tie gives zero, not either peak divided by
`n`. This is the local similarity score of Ruan et al. (2006). -/
noncomputable def score {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) : ℝ :=
  let p := peak hn D X Y
  let q := peak hn D (-X) Y
  Real.sign (p - q) * (max p q / n)

/-- `|score hn D X Y|` is `0` if `peak hn D X Y = peak hn D (-X) Y`, and
`max (peak hn D X Y) (peak hn D (-X) Y) / n` otherwise. -/
theorem abs_score {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) :
    |score hn D X Y| = if peak hn D X Y = peak hn D (-X) Y then 0
      else max (peak hn D X Y) (peak hn D (-X) Y) / n := by
  let p := peak hn D X Y
  let q := peak hn D (-X) Y
  change |Real.sign (p - q) * (max p q / n)| = if p = q then 0 else max p q / n
  have hp : 0 ≤ p := peak_nonneg hn D X Y
  rw [abs_mul, abs_of_nonneg (div_nonneg (hp.trans (le_max_left p q)) (Nat.cast_nonneg n))]
  rcases lt_trichotomy p q with h | h | h
  · simp [Real.sign, sub_neg.mpr h, h.ne]
  · simp [Real.sign, h]
  · simp [Real.sign, not_lt.mpr (sub_nonneg.mpr h.le), sub_pos.mpr h, h.ne']

private theorem lt_max_peak_iff {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) (t : ℝ) :
    t < max (peak hn D X Y) (peak hn D (-X) Y) ↔ ∃ k ∈ lagWindow n D,
      t < cell X Y (k.1 + 1) (k.2 + 1) ∨ t < cell (-X) Y (k.1 + 1) (k.2 + 1) := by
  simp only [lt_max_iff, peak, Finset.lt_sup'_iff]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨k, hk, Or.inl h⟩
    · exact ⟨k, hk, Or.inr h⟩
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, h⟩

/-- If `x < |score hn D X Y|`, then some `k ∈ lagWindow n D` has
`x * n < cell X Y (k.1 + 1) (k.2 + 1)` or `x * n < cell (-X) Y (k.1 + 1) (k.2 + 1)`: every
strict score exceedance has a signed endpoint witness, even on a tie and for negative
thresholds (Durno et al., Lemma 1). -/
theorem exists_cell_of_lt_abs_score {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) (x : ℝ)
    (hx : x < |score hn D X Y|) : ∃ k ∈ lagWindow n D,
      x * n < cell X Y (k.1 + 1) (k.2 + 1) ∨ x * n < cell (-X) Y (k.1 + 1) (k.2 + 1) := by
  apply (lt_max_peak_iff hn D X Y _).mp
  apply (lt_div_iff₀ (show 0 < (n : ℝ) from Nat.cast_pos.mpr hn)).mp
  rw [abs_score] at hx
  split at hx
  · exact hx.trans_le (div_nonneg ((peak_nonneg hn D X Y).trans (le_max_left _ _))
      (Nat.cast_nonneg n))
  · exact hx

/-- If `peak hn D X Y ≠ peak hn D (-X) Y`, then `x < |score hn D X Y|` holds exactly when some
`k ∈ lagWindow n D` has `x * n < cell X Y (k.1 + 1) (k.2 + 1)` or
`x * n < cell (-X) Y (k.1 + 1) (k.2 + 1)`: outside the tie event the signed score tail equals
the indexed union of endpoint tails (Durno et al., Lemma 1). -/
theorem lt_abs_score_iff_of_ne {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : ℕ → ℝ) (x : ℝ)
    (hne : peak hn D X Y ≠ peak hn D (-X) Y) :
    x < |score hn D X Y| ↔ ∃ k ∈ lagWindow n D,
      x * n < cell X Y (k.1 + 1) (k.2 + 1) ∨ x * n < cell (-X) Y (k.1 + 1) (k.2 + 1) := by
  rw [abs_score, ite_eq_right hne, lt_div_iff₀ (show 0 < (n : ℝ) from Nat.cast_pos.mpr hn)]
  exact lt_max_peak_iff hn D X Y _

/-- A measurable series in each coordinate gives a measurable reflected endpoint. -/
theorem measurable_cell {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℕ → ℝ)
    (hX : ∀ k, Measurable (fun ω => X ω k)) (hY : ∀ k, Measurable (fun ω => Y ω k))
    (i j : ℕ) : Measurable (fun ω => cell (X ω) (Y ω) i j) := by
  induction i generalizing j with
  | zero => simpa only [cell_zero_left] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  | succ i ih =>
    cases j with
    | zero =>
      simpa only [cell_zero_right] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
    | succ j =>
      simp only [cell_succ_succ]
      exact measurable_const.max ((ih j).add ((hX i).mul (hY j)))

/-- Coordinate measurability suffices for the signed statistic, including on the tie set. -/
theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) (D : ℕ)
    (X Y : Ω → ℕ → ℝ) (hX : ∀ k, Measurable (fun ω => X ω k))
    (hY : ∀ k, Measurable (fun ω => Y ω k)) : Measurable (fun ω => score hn D (X ω) (Y ω)) := by
  have hpeak (U : Ω → ℕ → ℝ) (hU : ∀ k, Measurable (fun ω => U ω k)) :
      Measurable (fun ω => peak hn D (U ω) (Y ω)) := by
    have h := Finset.measurable_sup' (lagWindow_nonempty hn D)
      (f := fun k ω => cell (U ω) (Y ω) (k.1 + 1) (k.2 + 1))
      (fun k _ => measurable_cell U Y hU hY (k.1 + 1) (k.2 + 1))
    convert h using 1
    ext ω
    rw [peak, Finset.sup'_apply]
  have hp := hpeak X hX
  have hq := hpeak (fun ω => -(X ω)) (fun k => (hX k).neg)
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  exact (hs.comp (hp.sub hq)).mul ((hp.max hq).div measurable_const)

/-- Boole's bound over both signs at every lag-window cell:
`μ {x < |score|} ≤ ∑ k ∈ lagWindow n D, (μ {x * n < cell X Y (k.1 + 1) (k.2 + 1)} +
μ {x * n < cell (-X) Y (k.1 + 1) (k.2 + 1)})`. For measurable series under a
probability measure, all terms are event probabilities. The outer-measure inequality itself
needs neither measurability nor any relation between the laws of the cells. This is the Boole step
of the proof of Durno et al., Theorem 4. -/
theorem measure_score_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (D : ℕ) (X Y : Ω → ℕ → ℝ) (x : ℝ) :
    μ {ω | x < |score hn D (X ω) (Y ω)|} ≤ ∑ k ∈ lagWindow n D,
      (μ {ω | x * n < cell (X ω) (Y ω) (k.1 + 1) (k.2 + 1)} +
       μ {ω | x * n < cell (-(X ω)) (Y ω) (k.1 + 1) (k.2 + 1)}) := by
  let A (k : ℕ × ℕ) := {ω | x * n < cell (X ω) (Y ω) (k.1 + 1) (k.2 + 1)}
  let B (k : ℕ × ℕ) := {ω | x * n < cell (-(X ω)) (Y ω) (k.1 + 1) (k.2 + 1)}
  calc
    _ ≤ μ (⋃ k ∈ lagWindow n D, A k ∪ B k) := by
      apply measure_mono
      intro ω hω
      obtain ⟨k, hk, he⟩ := exists_cell_of_lt_abs_score hn D (X ω) (Y ω) x hω
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, he⟩⟩
    _ ≤ ∑ k ∈ lagWindow n D, μ (A k ∪ B k) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => measure_union_le (A k) (B k)

/-- CDF of the absolute value of a standard normal: the normal mass of `[-y,y]`.
For a negative `y` this interval is empty. -/
noncomputable def halfNormalCDF (y : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Icc (-y) y)

/-- `normalTailEstimate n D x σ = 2 * #(lagWindow n D) * (1 - halfNormalCDF (x * √n / σ))`, the
full-horizon normal plug-in for the Boole sum (Durno et al., Theorem 4). It replaces *each*
signed cell tail by `1 - G(x √n / σ)`. -/
noncomputable def normalTailEstimate (n D : ℕ) (x : ℝ) (σ : {s : ℝ // 0 < s}) : ℝ :=
  2 * ((lagWindow n D).card : ℝ) * (1 - halfNormalCDF (x * Real.sqrt n / σ.val))

/-- For any real `P` and `N` (for instance the cell tail probabilities), the absolute substitution
error in the Boole sum is bounded by the sum of the individual absolute errors. This comparison
requires no rate hypothesis. It does not estimate the gap between the score probability and the
Boole sum, or bound the relative error of a small tail. -/
theorem abs_sum_sub_normalTailEstimate_le (n D : ℕ) (x : ℝ) (σ : {s : ℝ // 0 < s})
    (P N : ℕ × ℕ → ℝ) :
    let q := 1 - halfNormalCDF (x * Real.sqrt n / σ.val)
    |(∑ k ∈ lagWindow n D, (P k + N k)) - normalTailEstimate n D x σ| ≤
      ∑ k ∈ lagWindow n D, (|P k - q| + |N k - q|) := by
  let q := 1 - halfNormalCDF (x * Real.sqrt n / σ.val)
  let s := lagWindow n D
  change |(∑ k ∈ s, (P k + N k)) - 2 * (s.card : ℝ) * q| ≤ _
  calc
    _ = |∑ k ∈ s, ((P k - q) + (N k - q))| := by
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ k ∈ s, |(P k - q) + (N k - q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => abs_add_le _ _

end ProbabilityTheory.LocalSimilarity
