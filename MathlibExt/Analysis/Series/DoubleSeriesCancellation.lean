/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Signed double series with zero row sums and divergent column sums

Place successive partial sums of a prescribed column-sum sequence on the diagonal and their
negatives just to its right. Every inner series is finitely supported. The outer series of
column sums may nevertheless diverge to positive infinity while all row sums vanish.
-/

public section

open Set Finset Filter
open scoped Topology

namespace Real

/-- **A two-diagonal array for prescribed column sums.**
Given a real sequence $u_0,u_1,\ldots$, let $p_m=\sum_{k=0}^m u_k$. In row $m$ of its
cancellation array put $p_m$ at column $m$, $-p_m$ at column $m+1$, and zero elsewhere.
Indices start at zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 2,
p. 135, https://measure.axler.net/; the array for arbitrary column sums is constructed here. -/
@[expose] noncomputable def rowCancellationArray (u : ℕ → ℝ) (m n : ℕ) : ℝ :=
  (if n = m then ∑ k ∈ range (m + 1), u k else 0) -
    (if n = m + 1 then ∑ k ∈ range (m + 1), u k else 0)

/-- **Row and column sums of the cancellation array.**
For any real sequence $u$, write $p_m=\sum_{k=0}^m u_k$ and let $a_{m,n}$ be $p_m$ if
$n=m$, $-p_m$ if $n=m+1$, and zero otherwise. For each $m$ the sum over $n$ is zero;
for each $n$ the sum over $m$ is $u_n$. Both inner series converge unconditionally.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 2(a),
p. 135, https://measure.axler.net/; the arbitrary prescribed-column version is derived here. -/
theorem rowCancellationArray_hasSum (u : ℕ → ℝ) :
    (∀ m, HasSum (rowCancellationArray u m) 0) ∧
      ∀ n, HasSum (fun m ↦ rowCancellationArray u m n) (u n) := by
  let p (m : ℕ) := ∑ k ∈ range (m + 1), u k
  constructor
  · intro m
    change HasSum (fun n ↦ (if n = m then p m else 0) - (if n = m + 1 then p m else 0)) 0
    simpa only [sub_self] using (hasSum_ite_eq m (p m)).sub (hasSum_ite_eq (m + 1) (p m))
  · intro n
    have hdiag : HasSum (fun m : ℕ ↦ if n = m then p m else 0) (p n) := by
      convert hasSum_ite_eq n (p n) using 1
      ext m
      rcases eq_or_ne m n with rfl | h
      · simp
      · simp [h, Ne.symm h]
    cases n with
    | zero =>
      simpa [rowCancellationArray, p] using hdiag
    | succ j =>
      have habove : HasSum (fun m : ℕ ↦ if j + 1 = m + 1 then p m else 0) (p j) := by
        convert hasSum_ite_eq j (p j) using 1
        ext m
        rcases eq_or_ne m j with rfl | h
        · simp
        · simp [h, Ne.symm h]
      have he : p (j + 1) - p j = u (j + 1) := by simp [p, sum_range_succ]
      exact he ▸ hdiag.sub habove

/-- **A signed double series with outer sums zero and positive infinity.**
There is an array of real numbers $a_{m,n}$, indexed from zero, with a convergent series in
every row and every column. Summing the row sums gives zero, whereas the partial sums of the
column sums tend to $+\infty$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 2(a),
p. 135, https://measure.axler.net/; the indices are shifted to start at zero. -/
theorem exists_double_series_zero_rows_divergent_columns :
    ∃ a : ℕ → ℕ → ℝ, (∀ m, Summable (a m)) ∧ (∀ n, Summable (fun m ↦ a m n)) ∧
      HasSum (fun m ↦ ∑' n, a m n) 0 ∧
      Tendsto (fun N ↦ ∑ n ∈ range N, ∑' m, a m n) atTop atTop := by
  let a := rowCancellationArray (fun _ ↦ 1)
  obtain ⟨hr, hc⟩ := rowCancellationArray_hasSum (fun _ ↦ 1)
  refine ⟨a, fun m ↦ (hr m).summable, fun n ↦ (hc n).summable, ?_, ?_⟩
  · exact (hasSum_zero (β := ℕ) (α := ℝ)).congr_fun fun m ↦ (hr m).tsum_eq
  · have hcol (n : ℕ) : (∑' m, a m n) = 1 := (hc n).tsum_eq
    simp only [hcol, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact tendsto_natCast_atTop_atTop

/-- **Why the divergent-column array does not satisfy Tonelli or Fubini.**
For the cancellation array of the constant sequence $u_n=1$ write $a_{m,n}$ for its entries:
row $m$ has $m+1$ at index $m$ and $-(m+1)$ at index $m+1$. At least one entry is negative,
and the absolute values are not summable as a single family indexed by $\mathbb N^2$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 2(b),
p. 135, https://measure.axler.net/; the two failed hypotheses are proved here for the
particular array realizing part (a). -/
theorem rowCancellationArray_one_negative_not_summable_abs :
    (∃ m n, rowCancellationArray (fun _ ↦ 1) m n < 0) ∧
      ¬Summable (fun p : ℕ × ℕ ↦ |rowCancellationArray (fun _ ↦ 1) p.1 p.2|) := by
  constructor
  · exact ⟨0, 1, by norm_num [rowCancellationArray]⟩
  · intro h
    let a := rowCancellationArray (fun _ ↦ 1)
    have h' : Summable (fun p : ℕ × ℕ ↦ a p.1 p.2) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using h)
    have hc := h'.prod_symm.prod
    obtain ⟨_, hs⟩ := rowCancellationArray_hasSum (fun _ ↦ 1)
    have hones : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      convert hc using 1
      funext n
      exact (hs n).tsum_eq.symm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hones.tendsto_atTop_zero)

end Real
