/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The null mean of the Kruskal–Wallis statistic

The null mean `C - 1` follows from the proved second moments of the sample
rank sums and the partition identity for the sample sizes. This proves the
mean component of the mean-and-variance task; the fourth-moment calculation
needed for the variance is separate.

## References

* W. H. Kruskal, "A nonparametric test for the several sample problem",
  Ann. Math. Statist. 23 (1952), 525–540, p. 526.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

variable {C N : ℕ}

private lemma average_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, permAverage (f i) := by
  simp only [permAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma average_const_mul (a : ℝ) (f : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => a * f σ) = a * permAverage f := by
  simp only [permAverage, ← Finset.mul_sum, mul_div_assoc]

private lemma average_div (f : Equiv.Perm (Fin N) → ℝ) (a : ℝ) :
    permAverage (fun σ => f σ / a) = permAverage f / a := by
  simp only [permAverage, ← Finset.sum_div]
  ring

private lemma sum_sizes (g : Fin N → Fin C) : ∑ i, (sampleSize g i : ℝ) = N := by
  have h : ∑ i, sampleSize g i = N := by
    simpa only [sampleSize, ← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin] using
      (Finset.sum_fiberwise Finset.univ g fun _ => (1 : ℕ))
  exact_mod_cast h

/-- **Null mean of the Kruskal–Wallis statistic.** With nonempty groups and
`N ≥ 2`, its average over all `N!` rankings equals the number of groups minus
one. This is the first component of Kruskal's null mean-and-variance formula.

Source: W. H. Kruskal, "A nonparametric test for the several sample problem",
Ann. Math. Statist. 23 (1952), 525–540, p. 526. -/
theorem kruskalWallis_mean (g : Fin N → Fin C) (hN : 2 ≤ N)
    (hn : ∀ i, 0 < sampleSize g i) :
    permAverage (kruskalWallis g) = C - 1 := by
  classical
  have hH : kruskalWallis g = fun σ => 12 / ((N : ℝ) * (N + 1)) *
      ∑ i, ((rankSum g σ i : ℝ) - sampleSize g i * (N + 1) / 2) ^ 2 / sampleSize g i := by
    funext σ
    rw [kruskalWallis_eq_sum_sq g (by omega) hn]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (sampleSize g i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn i)).ne'
    field_simp
  rw [hH, average_const_mul, average_sum]
  have hm := (rankSum_moments g hN hn).2.1
  simp only [average_div, hm]
  have hterm (i : Fin C) :
      (sampleSize g i : ℝ) * (N - sampleSize g i) * (N + 1) / 12 / sampleSize g i =
        ((N : ℝ) - sampleSize g i) * (N + 1) / 12 := by
    have hi : (sampleSize g i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn i)).ne'
    field_simp
  simp only [hterm, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sizes]
  have hN₀ : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < N by omega)).ne'
  have hN₁ : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end MathlibExt.Probability.Statistics.KruskalWallis
