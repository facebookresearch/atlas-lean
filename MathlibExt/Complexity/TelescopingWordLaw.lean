/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-!
# A distribution on binary inputs that is uniform within each positive length

Index a word by its positive length and its binary value within that width, retaining leading
zeros. The length probabilities telescope, whereas their first moment contains the harmonic
series. These two series must not be confused: the law is normalized but has infinite mean length.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Example 15.3, equations (1)–(2), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. We treat the first law only and put no
mass at length zero, where its printed denominator is zero.
-/

public section

namespace ComplexityTheory.InputLengthLaw

open Finset Filter
open scoped Topology ENNReal

/-- **Binary input with its positive width retained.**
An index $k\ge0$ denotes length $k+1$. At this length the word's binary value ranges from
zero to $2^{k+1}-1$, so leading zeros are retained and two words of different lengths differ.
There is no empty word in this sample space.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The definition here makes explicit the
positive-length support required by the first displayed mass formula. -/
abbrev Word := (k : ℕ) × Fin (2 ^ (k + 1))

private noncomputable def shell (k : ℕ) : ℝ := 1 / ((k + 1 : ℝ) * (k + 2))

private theorem shell_nonneg (k) : 0 ≤ shell k := by unfold shell; positivity

private theorem prefix_sum (N : ℕ) : ∑ k ∈ range N, shell k = 1 - 1 / (N + 1 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]; unfold shell; push_cast
    field_simp; ring

private theorem shell_sum : HasSum shell 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg shell_nonneg]
  simpa only [prefix_sum, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def mass (k : ℕ) : ℝ := shell k / 2 ^ (k + 1)

private theorem mass_nonneg (k) : 0 ≤ mass k := div_nonneg (shell_nonneg _) (by positivity)

private theorem shell_total (k : ℕ) :
    (∑ _ : Fin (2 ^ (k + 1)), mass k) = shell k := by
  simp [mass]; field_simp

private theorem normalized : ∑' w : Word, ENNReal.ofReal (mass w.1) = 1 := by
  rw [tsum_sigma (fun k (_ : Fin (2 ^ (k + 1))) ↦ ENNReal.ofReal (mass k))]
  have h (k : ℕ) : (∑' _ : Fin (2 ^ (k + 1)), ENNReal.ofReal (mass k)) =
      ENNReal.ofReal (shell k) := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mass_nonneg k), shell_total]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg shell_nonneg shell_sum.summable, shell_sum.tsum_eq]
  norm_num

/-- **Probability law uniform within each positive word length.**
Every binary word of length $n\ge1$ receives probability $1/(2^n n(n+1))$. Grouping by length
gives probability $1/(n(n+1))$ for that length, and those probabilities sum to one. Binary
words of the same length have equal mass; words of different lengths do not in general.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 15.3, equations (1)–(2), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source lists the word masses and their normalization. Here the first law is normalized on
positive lengths. -/
noncomputable def law : PMF Word :=
  ⟨fun w ↦ ENNReal.ofReal (mass w.1), CompleteLattice.summable.hasSum_iff.mpr normalized⟩

/-- **Point mass of a word.**
For a word with length index $k$ and unsigned value $r<2^{k+1}$, its real probability equals
$1/((k+1)(k+2)2^{k+1})$, independently of $r$.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equation (1), p. 270,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the stated positive-length
mass with the shifted index $k=n-1$. -/
theorem atom (k : ℕ) (r : Fin (2 ^ (k + 1))) :
    (law ⟨k,r⟩).toReal = 1 / ((k + 1 : ℝ) * (k + 2) * 2 ^ (k + 1)) := by
  change (ENNReal.ofReal (mass k)).toReal = _
  rw [ENNReal.toReal_ofReal (mass_nonneg _), mass, shell, div_div]

/-- **Inclusive shortlex distribution function.**
At the length-$(k+1)$ word of unsigned rank $r$, the mass of all strictly shorter words plus
the first $r+1$ words of the current length equals $1-1/(k+1)$ plus $(r+1)$ times its point
mass. This includes rank zero and the last rank; all fractions are exact rational numbers.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 15.3, equations (1)–(2) and (4)–(5), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text defines inclusive cumulative mass and describes its order as lexicographic. The
closed form for the specific length-first order is proved here. -/
theorem shortlex_cdf (k : ℕ) (r : Fin (2 ^ (k + 1))) :
    (∑ j ∈ range k, ∑ v : Fin (2 ^ (j + 1)), (law ⟨j,v⟩).toReal) +
      ∑ v ∈ Iic r, (law ⟨k,v⟩).toReal =
      1 - 1 / (k + 1 : ℝ) + (r.val + 1) / ((k + 1 : ℝ) * (k + 2) * 2 ^ (k + 1)) := by
  have h (j : ℕ) (v : Fin (2 ^ (j + 1))) : (law ⟨j,v⟩).toReal = mass j :=
    ENNReal.toReal_ofReal (mass_nonneg _)
  simp only [h, shell_total, prefix_sum]
  rw [sum_const, nsmul_eq_mul, Fin.card_Iic]; push_cast
  unfold mass shell; field_simp

/-- **Evaluating the shortlex cumulative mass with rational arithmetic.**
For a positive-width binary word, return the cumulative probability through that word, including
its point mass. The rank is zero-based inside its width; the first one-bit word has cumulative
mass $1/4$, and the last word of width $n$ has cumulative mass $n/(n+1)$.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 15.3, equations (1)–(2) and (4)–(5), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text discusses cumulative mass in what it calls lexicographic order. The rational
evaluator for length-first ordering is defined here. -/
def cumulative (k : ℕ) (r : Fin (2 ^ (k + 1))) : ℚ :=
  1 - 1 / (k + 1 : ℚ) + (r.val + 1) / ((k + 1 : ℚ) * (k + 2) * 2 ^ (k + 1))

/-- **The rational evaluator gives the actual inclusive probability.**
At any positive-width word, converting the rational evaluator's answer to a real number gives
the sum of the law over every word of smaller width and every word up to the given rank at
that width. The sum includes leading-zero words at each width.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 15.3, equations (1)–(2) and (4)–(5), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text discusses cumulative mass for ordered strings. Exact correctness of this rational
evaluator for the chosen length-first order is proved here. -/
theorem cumulative_correct (k : ℕ) (r : Fin (2 ^ (k + 1))) :
    (cumulative k r : ℝ) = (∑ j ∈ range k, ∑ v : Fin (2 ^ (j + 1)), (law ⟨j,v⟩).toReal) +
      ∑ v ∈ Iic r, (law ⟨k,v⟩).toReal := by
  rw [shortlex_cdf]; push_cast [cumulative]; rfl

/-- **Exact probability of exceeding a length cutoff.**
For a natural cutoff $m$, the total probability of all binary words longer than $m$ is
$1/(m+1)$. Setting $m=0$ gives mass one, while any finite cutoff leaves positive mass in the
tail. The outer sum runs over the extra length beyond the cutoff and the inner sum over ranks.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equations (1)–(2), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This sharp tail is derived here by
telescoping the source's first length distribution. -/
theorem tail (m : ℕ) : (∑' i : ℕ, ∑ v : Fin (2 ^ (i + m + 1)),
    (law ⟨i + m,v⟩).toReal) = 1 / (m + 1 : ℝ) := by
  have h (j : ℕ) (v : Fin (2 ^ (j + 1))) : (law ⟨j,v⟩).toReal = mass j :=
    ENNReal.toReal_ofReal (mass_nonneg _)
  simp only [h, shell_total]
  have ht := ((hasSum_nat_add_iff' m).2 shell_sum).tsum_eq
  simpa only [prefix_sum, sub_sub_cancel] using ht

/-- **The mean bit length of this input distribution is infinite.**
For each cutoff $N$, count the contributions to expected length from all words of lengths
$1$ through $N$. These truncated expectations tend to positive infinity, even though the word
masses sum to one. In particular a cost linear in length need not have finite ordinary mean.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equations (1)–(2), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the law, not this
moment conclusion. The divergence is derived here by summing the length contributions. -/
theorem mean_length_diverges : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
    ∑ v : Fin (2 ^ (k + 1)), (k + 1 : ℝ) * (law ⟨k,v⟩).toReal) atTop atTop := by
  have term (k : ℕ) : (∑ v : Fin (2 ^ (k + 1)), (k + 1 : ℝ) * (law ⟨k,v⟩).toReal) =
      1 / (k + 2) := by
    simp only [atom, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]; field_simp
  simp_rw [term]
  apply tendsto_atTop_mono (f := fun N : ℕ ↦ (∑ k ∈ range N, 1 / ((k : ℝ) + 1)) / 2) _
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  intro N; rw [Finset.sum_div]; apply sum_le_sum; intro k _
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

end ComplexityTheory.InputLengthLaw
