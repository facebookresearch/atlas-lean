/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatrixDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Combinatorics.SmoothedKomlos

/-!
# A sublogarithmic bound for the Komlós constant

The signing weights of the Gram–Schmidt walk
(`MatrixDiscrepancy.exists_subgaussian_coloring_weights`) make every row of `A x` subgaussian.
A union bound over the `n` rows gives a signing whose rows all have absolute value below any
`t > 0` with `4 log (2 n) < t ^ 2`. For `t = ε log n` this holds once `n` is large, so the
Komlós constant in dimension `n` is `o(log n)`; with `ε = 1` it is at most `log n` for large `n`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace
open MatrixDiscrepancy

namespace KomlosDiscrepancyWanted

/-- **Statement of the sublogarithmic Komlós bound.** The proposition that for every real
$\varepsilon > 0$ there is a natural number $N \ge 3$ such that for every natural number
$n \ge N$, the Komlós constant in dimension $n$ is at most $\varepsilon \log n$, where $\log$ is
the natural logarithm. In other words, the Komlós constant in dimension $n$ is $o(\log n)$.

Source: optimization catalogue C24a, line 36, the `o(log n)` comment. -/
def banaszczykSublogUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (ε * Real.log n)

/-- **Beck–Spencer–Gluskin logarithmic upper bound (statement).** The statement that there are a
real number $c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$,
the Komlós constant in dimension $n$ is at most $c \log n$, where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 35, Beck (1981), Spencer (1985), and
Gluskin (1989); their full original theorem texts remain a primary-source gap. -/
def beckSpencerGluskinLogUpperBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (c * Real.log n)

/-- Column `j` of a square matrix, as a vector of Euclidean space. -/
private noncomputable def column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => A i j)

/-- Testing the signed sum of the columns against `s` times a coordinate vector reads off `s`
times that row of `A x`. -/
private theorem inner_single_signed_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (i : Fin n) (s : ℝ) :
    ⟪EuclideanSpace.single i s, ∑ j, (if x j then (1 : ℝ) else -1) • column A j⟫_ℝ =
      s * A.mulVec (fun j => if x j then (1 : ℝ) else -1) i := by
  rw [EuclideanSpace.inner_single_left, conj_trivial]
  congr 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, column, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Union bound over the rows.** If `A` is a square matrix whose columns have Euclidean norm at
most one, and `t > 0` satisfies `4 log (2 n) < t ^ 2`, then some signing `x` has
`‖A x‖_∞ < t`. -/
private theorem exists_signing_norm_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ColumnAdmissible A) {t : ℝ} (ht : 0 < t)
    (hlog : 4 * Real.log (2 * (n : ℝ)) < t ^ 2) :
    ∃ x : Fin n → Fin 2, ‖A.mulVec (fun j => signValue (x j))‖ < t := by
  classical
  obtain ⟨w, hw, hw1, hexp⟩ := exists_subgaussian_coloring_weights (column A)
    (fun j => (columnAdmissible_iff_euclidean A).mp hA j)
  let y : (Fin n → Bool) → Fin n → ℝ := fun x =>
    A.mulVec (fun j => if x j then (1 : ℝ) else -1)
  have hrow : ∀ (i : Fin n) (s : ℝ), ∑ x, w x * Real.exp (s * y x i) ≤ Real.exp (s ^ 2) := by
    intro i s
    have h := hexp (EuclideanSpace.single i s)
    have hnorm : ‖EuclideanSpace.single i s‖ ^ 2 = s ^ 2 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    simpa only [inner_single_signed_columns, hnorm] using h
  by_contra hcon
  push Not at hcon
  have hbig : ∀ x : Fin n → Bool, ∃ i, t ≤ |y x i| := by
    intro x
    let x' : Fin n → Fin 2 := fun j => if x j then 1 else 0
    have hsig : (fun j => signValue (x' j)) = fun j => if x j then (1 : ℝ) else -1 := by
      funext j
      by_cases h : x j <;> simp [x', signValue, h]
    have hx := hcon x'
    rw [hsig] at hx
    by_contra hno
    push Not at hno
    have hlt : ‖y x‖ < t := (pi_norm_lt_iff ht).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hno i
    exact absurd hx (not_le.mpr hlt)
  set s := t / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hpoint : ∀ x, Real.exp (s * t) ≤
      ∑ i, (Real.exp (s * y x i) + Real.exp ((-s) * y x i)) := by
    intro x
    obtain ⟨i, hi⟩ := hbig x
    have h1 : Real.exp (s * t) ≤ Real.exp (s * y x i) + Real.exp ((-s) * y x i) := by
      rcases le_abs.mp hi with h | h
      · have : s * t ≤ s * y x i := mul_le_mul_of_nonneg_left h hs0
        have h2 := Real.exp_le_exp.mpr this
        linarith [Real.exp_pos ((-s) * y x i)]
      · have : s * t ≤ (-s) * y x i := by nlinarith
        have h2 := Real.exp_le_exp.mpr this
        linarith [Real.exp_pos (s * y x i)]
    exact h1.trans (Finset.single_le_sum (f := fun j =>
      Real.exp (s * y x j) + Real.exp ((-s) * y x j))
      (fun j _ => by positivity) (Finset.mem_univ i))
  have hsum : Real.exp (s * t) ≤ 2 * (n : ℝ) * Real.exp (s ^ 2) := by
    calc
      Real.exp (s * t) = ∑ x, w x * Real.exp (s * t) := by
        rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ x, w x * ∑ i, (Real.exp (s * y x i) + Real.exp ((-s) * y x i)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x)
      _ = ∑ i, (∑ x, w x * Real.exp (s * y x i) + ∑ x, w x * Real.exp ((-s) * y x i)) := by
        simp_rw [Finset.mul_sum, mul_add]
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin n, (Real.exp (s ^ 2) + Real.exp ((-s) ^ 2)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hrow i s) (hrow i (-s))
      _ = 2 * (n : ℝ) * Real.exp (s ^ 2) := by
        simp only [neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hsplit : Real.exp (s * t) = Real.exp (t ^ 2 / 4) * Real.exp (s ^ 2) := by
    rw [← Real.exp_add, hs]
    congr 1
    ring
  rw [hsplit] at hsum
  have hmain : Real.exp (t ^ 2 / 4) ≤ 2 * (n : ℝ) :=
    le_of_mul_le_mul_right hsum (Real.exp_pos _)
  have hpos : 0 < 2 * (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hmain
  have hle : t ^ 2 / 4 ≤ Real.log (2 * (n : ℝ)) := (Real.le_log_iff_exp_le hpos).mpr hmain
  linarith

/-- **Sublogarithmic bound for the Komlós problem.** For every real $\varepsilon > 0$ there is a
natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós constant in
dimension $n$ is at most $\varepsilon \log n$, where $\log$ is the natural logarithm. In other
words, the Komlós constant in dimension $n$ is $o(\log n)$.

Source: optimization catalogue C24a, line 36, its sublogarithmic comment. -/
theorem banaszczykSublogUpperBound_holds : banaszczykSublogUpperBound := by
  intro ε hε
  refine ⟨max 3 ⌈Real.exp (8 / ε ^ 2 + 1)⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hn' : Real.exp (8 / ε ^ 2 + 1) ≤ n := by
    have h1 := Nat.le_ceil (Real.exp (8 / ε ^ 2 + 1))
    have h2 : ((⌈Real.exp (8 / ε ^ 2 + 1)⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn'
  have hL : 8 / ε ^ 2 + 1 ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).mpr hn'
  have hε2 : 0 < ε ^ 2 := by positivity
  have hdiv : ε ^ 2 * (8 / ε ^ 2) = 8 := mul_div_cancel₀ _ hε2.ne'
  have hdiv0 : 0 ≤ 8 / ε ^ 2 := by positivity
  have hL1 : 1 ≤ Real.log n := by linarith
  have hεL : 8 < ε ^ 2 * Real.log n := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkey : 4 * Real.log (2 * (n : ℝ)) < (ε * Real.log n) ^ 2 := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    have h8 : 8 * Real.log n < ε ^ 2 * Real.log n * Real.log n := by nlinarith
    nlinarith
  have ht : 0 < ε * Real.log n := by positivity
  rw [dimensionConstant_le_iff]
  intro A hA
  obtain ⟨x, hx⟩ := exists_signing_norm_lt A hA ht hkey
  exact (discrepancy_le_signing A x).trans (ENNReal.ofReal_le_ofReal hx.le)

/-- **Beck–Spencer–Gluskin logarithmic upper bound for the Komlós constant.** There are a real
number $c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the
Komlós constant in dimension $n$ (the supremum of the discrepancy of real $n \times n$ matrices
whose columns all have Euclidean norm at most $1$, taken in $[0, \infty]$) is at most $c \log n$,
where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 35, Beck, Spencer, and Gluskin. -/
theorem beckSpencerGluskinLogUpperBound_holds : beckSpencerGluskinLogUpperBound :=
  ⟨1, one_pos, by simpa only [one_mul] using banaszczykSublogUpperBound_holds 1 one_pos⟩

end KomlosDiscrepancyWanted
