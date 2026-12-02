/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.Normalization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Modified centered log-ratio transform for zero-inflated compositions

A sample with parts `ι` (the relative abundances or the read counts of the taxa) is a vector
`x : ι → ℝ` with nonnegative entries, some of them zero. Let `N = {j | x j ≠ 0}` be its non-zero
set and `g̃ x = (∏ j ∈ N, x j) ^ (1 / #N)` the geometric mean of its non-zero entries. For a shift
`ε`, the modified centered log-ratio transform of Yoon, Gaynanova and Müller (2019) keeps the
zeros at `0` and maps each non-zero entry to `log (x j / g̃ x) + ε`. For `ε = 0` it is Aitchison's
centered log-ratio transform `clr` (`Domains.Biology.Omics.Normalization`) of the non-zero
entries alone, so no pseudocount is needed. For a data set of samples `X i`, the data-driven shift
is `ε = |z_min| + c`, where `z_min` is the least value of `log (X i j / g̃ (X i))` over the
non-zero entries of all the samples and `c > 0` is a constant: every non-zero entry is then
mapped to a value at least `c`, so the zeros stay strictly below all non-zero values and each
sample keeps the order of its entries. The transform is invariant under scaling a sample by any
`a > 0`, so it applies to counts as well as to proportions.

## Main results

* `Domains.Biology.Omics.ModifiedCenteredLogRatio.mclr`: the transform `mclr ε x`.
* `Domains.Biology.Omics.ModifiedCenteredLogRatio.mclr_spec`: for `ε = 0` the transform is `clr`
  of the non-zero entries of a nonnegative vector; it is invariant under scaling a nonnegative
  vector by any `a > 0`, for every `ε`; and for nonnegative samples `X i`, `c > 0` and
  `z_min` the least value of `mclr 0 (X i) j` over the non-zero entries, the shift
  `ε = |z_min| + c` maps every non-zero entry to a value at least `c`, keeps every zero entry
  strictly below every non-zero entry of the data set, and preserves the order of the entries
  of each sample.

## References

* G. Yoon, I. Gaynanova and C. L. Müller, "Microbial Networks in SPRING - Semi-parametric
  Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data",
  *Frontiers in Genetics* 10 (2019), 516, §2.3, Eq. (2) and Figure 1: the transform and the
  data-driven shift. https://doi.org/10.3389/fgene.2019.00516
* J. Aitchison, "The statistical analysis of compositional data", *J. R. Stat. Soc. B* 44
  (1982), 139–177: the centered log-ratio transform.
-/

@[expose] public section

open Finset MathlibExt.Biology.Omics.Normalization

namespace Domains.Biology.Omics.ModifiedCenteredLogRatio

variable {ι : Type*} [Fintype ι]

/-- **Modified centered log-ratio transform.** For a vector `x : ι → ℝ` of parts, with non-zero
set `N = {j | x j ≠ 0}`, geometric mean of the non-zero entries `g̃ x = (∏ j ∈ N, x j) ^ (1 / #N)`
and a shift `ε`, `mclr ε x j = 0` if `x j = 0` and `mclr ε x j = log (x j / g̃ x) + ε` if
`x j ≠ 0`. The source takes a composition (nonnegative entries summing to one) with a non-zero
entry and `ε ≥ 0`; the formula is read for every `x` and every real `ε`, and a vector with no
non-zero entry is mapped to `0`. The case `ε = 0`, scale invariance and the data-driven shift
`ε = |z_min| + c` are `mclr_spec`.

Source: G. Yoon, I. Gaynanova and C. L. Müller, "Microbial Networks in SPRING - Semi-parametric
Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data",
*Frontiers in Genetics* 10 (2019), 516, §2.3, Eq. (2). -/
noncomputable def mclr (ε : ℝ) (x : ι → ℝ) : ι → ℝ := fun j =>
  if x j = 0 then 0
  else Real.log (x j / (∏ k ∈ {k | x k ≠ 0}, x k) ^ (1 / (#{k | x k ≠ 0} : ℝ))) + ε

/-- A zero entry is mapped to `0`. -/
private theorem mclr_of_eq_zero (ε : ℝ) {x : ι → ℝ} {j : ι} (hj : x j = 0) : mclr ε x j = 0 := by
  simp only [mclr, hj, ↓reduceIte]

/-- The shift is added to every non-zero entry. -/
private theorem mclr_of_ne_zero (ε : ℝ) {x : ι → ℝ} {j : ι} (hj : x j ≠ 0) :
    mclr ε x j = mclr 0 x j + ε := by
  simp only [mclr, hj, ↓reduceIte, add_zero]

/-- At a non-zero entry of a nonnegative vector, `log (x j / g̃ x)` is `log (x j)` minus the mean
of the logarithms of the non-zero entries. -/
private theorem mclr_eq_log_sub {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) {j : ι} (hj : x j ≠ 0) (ε : ℝ) :
    mclr ε x j =
      Real.log (x j) - (∑ k ∈ {k | x k ≠ 0}, Real.log (x k)) / #{k | x k ≠ 0} + ε := by
  have hpos : ∀ k ∈ ({k | x k ≠ 0} : Finset ι), 0 < x k :=
    fun k hk => (hx k).lt_of_ne' (mem_filter.1 hk).2
  have hP : 0 < ∏ k ∈ {k | x k ≠ 0}, x k := prod_pos hpos
  simp only [mclr, hj, ↓reduceIte]
  rw [Real.log_div hj (Real.rpow_pos_of_pos hP _).ne', Real.log_rpow hP,
    Real.log_prod fun k hk => (hpos k hk).ne']
  ring

/-- Two non-zero entries of a nonnegative vector are mapped in the same order. -/
private theorem mclr_le_mclr_iff {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) {j k : ι} (hj : x j ≠ 0)
    (hk : x k ≠ 0) (ε : ℝ) : mclr ε x j ≤ mclr ε x k ↔ x j ≤ x k := by
  rw [mclr_eq_log_sub hx hj, mclr_eq_log_sub hx hk, add_le_add_iff_right, sub_le_sub_iff_right,
    Real.log_le_log_iff ((hx j).lt_of_ne' hj) ((hx k).lt_of_ne' hk)]

/-- **Properties of the modified centered log-ratio transform.** Let `ι` be a finite set of parts,
and for `x : ι → ℝ` let `g̃ x = (∏ j ∈ N, x j) ^ (1 / #N)` be the geometric mean of its entries
in the non-zero set `N = {j | x j ≠ 0}`, so that `mclr ε x j = log (x j / g̃ x) + ε` for
`x j ≠ 0` and `mclr ε x j = 0` for `x j = 0`.

1. For `ε = 0` the transform is the ordinary centered log-ratio transform of the non-zero
   entries alone: for a nonnegative `x` and `x j ≠ 0`, `mclr 0 x j = log (x j / g̃ x)` is the
   coordinate at `j` of `clr` applied to the positive composition `(x k)` indexed by `N`.
2. Scale invariance: for every shift `ε`, every nonnegative `x` and every `a > 0`,
   `mclr ε (a • x) = mclr ε x`, so the transform applies to counts as well as to proportions.
3. The data-driven shift: let `X i : ι → ℝ`, for `i < n`, be nonnegative samples, let `c > 0`,
   and let `z_min` be the least value of `mclr 0 (X i) j = log (X i j / g̃ (X i))` over the
   non-zero entries `X i j ≠ 0` of all the samples. With `ε = |z_min| + c`, every non-zero entry
   is mapped to a value at least `c`: `X i j ≠ 0` implies `c ≤ mclr ε (X i) j`.
4. With the same `X`, `c`, `z_min` and `ε`, the zeros, all mapped to `0`, stay strictly below
   all non-zero values, in every sample and across the samples: `X i j = 0` and `X i' k ≠ 0`
   imply `mclr ε (X i) j < mclr ε (X i') k`. So the zeros are ties at the bottom.
5. With the same `X`, `c`, `z_min` and `ε`, each sample keeps the order of its entries:
   `X i j ≤ X i k` if and only if `mclr ε (X i) j ≤ mclr ε (X i) k`.

Source: G. Yoon, I. Gaynanova and C. L. Müller, "Microbial Networks in SPRING - Semi-parametric
Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data",
*Frontiers in Genetics* 10 (2019), 516, §2.3, for items 1 and 3 to 5. -/
theorem mclr_spec :
    (∀ (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) (j : ι) (hj : x j ≠ 0),
      mclr 0 x j = clr ⟨fun k : {k // x k ≠ 0} => x k, fun k => (hx k).lt_of_ne' k.2⟩ ⟨j, hj⟩) ∧
    (∀ (ε a : ℝ) (x : ι → ℝ), (∀ k, 0 ≤ x k) → 0 < a → mclr ε (a • x) = mclr ε x) ∧
    ∀ (n : ℕ) (X : Fin n → ι → ℝ) (c zmin : ℝ), (∀ i k, 0 ≤ X i k) → 0 < c →
      IsLeast {z | ∃ i j, X i j ≠ 0 ∧ mclr 0 (X i) j = z} zmin →
      (∀ i j, X i j ≠ 0 → c ≤ mclr (|zmin| + c) (X i) j) ∧
      (∀ i j i' k, X i j = 0 → X i' k ≠ 0 →
        mclr (|zmin| + c) (X i) j < mclr (|zmin| + c) (X i') k) ∧
      ∀ i j k, X i j ≤ X i k ↔ mclr (|zmin| + c) (X i) j ≤ mclr (|zmin| + c) (X i) k := by
  refine ⟨fun x hx j hj => ?_, fun ε a x hx ha => ?_, fun n X c zmin hX hc hz => ?_⟩
  · rw [mclr_eq_log_sub hx hj, add_zero]
    simp only [clr]
    rw [sum_subtype (p := (x · ≠ 0)) _ (fun k => by simp), Fintype.card_subtype]
  · funext j
    by_cases hj : x j = 0
    · rw [mclr_of_eq_zero ε (by simp [hj]), mclr_of_eq_zero ε hj]
    have hax : ∀ k, 0 ≤ (a • x) k := fun k => by simpa using mul_nonneg ha.le (hx k)
    have hs : univ.filter (fun k => (a • x) k ≠ 0) = univ.filter fun k => x k ≠ 0 :=
      filter_congr fun k _ => by simp [ha.ne']
    have hcard : (#{k | x k ≠ 0} : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ j, hj⟩))
    rw [mclr_eq_log_sub hax (by simp [ha.ne', hj]), mclr_eq_log_sub hx hj, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.log_mul ha.ne' hj,
      sum_congr rfl fun k hk => Real.log_mul ha.ne' (mem_filter.1 hk).2, sum_add_distrib,
      sum_const, nsmul_eq_mul]
    field_simp
    ring
  have hge : ∀ i j, X i j ≠ 0 → c ≤ mclr (|zmin| + c) (X i) j := fun i j hij => by
    rw [mclr_of_ne_zero _ hij]
    linarith [hz.2 ⟨i, j, hij, rfl⟩, neg_abs_le zmin]
  refine ⟨hge, fun i j i' k hij hik => ?_, fun i j k => ?_⟩
  · rw [mclr_of_eq_zero _ hij]
    exact hc.trans_le (hge i' k hik)
  by_cases hij : X i j = 0 <;> by_cases hik : X i k = 0
  · simp [hij, hik, mclr_of_eq_zero]
  · rw [mclr_of_eq_zero _ hij, hij]
    exact iff_of_true (hX i k) (hc.le.trans (hge i k hik))
  · rw [mclr_of_eq_zero _ hik, hik]
    exact iff_of_false ((hX i j).lt_of_ne' hij).not_ge (hc.trans_le (hge i j hij)).not_ge
  · exact (mclr_le_mclr_iff (hX i) hij hik _).symm

end Domains.Biology.Omics.ModifiedCenteredLogRatio
