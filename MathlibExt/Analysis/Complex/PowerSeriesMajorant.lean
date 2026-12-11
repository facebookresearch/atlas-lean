/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A geometric majorant for power series on the unit disk

Bound each summand by the corresponding term of a real geometric series. Rotating the geometric
series so its terms have the same argument at a prescribed point shows the bound is sharp there.
-/

public section

open Metric

namespace Complex

/-- **Geometric remainder bound for a power series with bounded coefficients.**
If $|c_n|\le M$, $|z|<1$ and $s=\sum_n c_n z^n$, then the error after the first $N$ terms
has modulus at most $M|z|^N/(1-|z|)$.

Source: A bound for the full sum with $M=1$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.11,
p. 162. The remainder estimate for arbitrary $M$ and $N$ is derived here. -/
theorem norm_power_series_remainder_le {c : ℕ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    {z s : ℂ} (hz : ‖z‖ < 1) (hs : HasSum (fun n => c n * z ^ n) s) (N : ℕ) :
    ‖s - ∑ n ∈ Finset.range N, c n * z ^ n‖ ≤ M * ‖z‖ ^ N / (1 - ‖z‖) := by
  have ht := (hasSum_nat_add_iff (f := fun n => c n * z ^ n)
    (g := s - ∑ n ∈ Finset.range N, c n * z ^ n) N).mpr (by simpa using hs)
  rw [div_eq_mul_inv]
  apply ht.norm_le_of_bounded ((hasSum_geometric_of_lt_one (norm_nonneg _) hz).mul_left
    (M * ‖z‖ ^ N))
  intro n
  rw [norm_mul, norm_pow, pow_add]
  calc
    ‖c (n + N)‖ * (‖z‖ ^ n * ‖z‖ ^ N) ≤ M * (‖z‖ ^ n * ‖z‖ ^ N) := by gcongr; exact hc _
    _ = M * ‖z‖ ^ N * ‖z‖ ^ n := by ring

/-- **Unit-bounded coefficients control the value throughout the unit disk.**
Suppose $f$ has a power series about zero on the open unit disk and every coefficient has
modulus at most one. Then $|f(z)|\le 1/(1-|z|)$ for every point $z$ of that disk.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.11,
p. 162. The power-series expansion on the disk is assumed directly. -/
theorem norm_le_of_unit_bounded_power_series {f : ℂ → ℂ} {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n => c n * z ^ n) (f z)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1 / (1 - ‖z‖) := by
  intro z hz
  simpa using norm_power_series_remainder_le hc (mem_ball_zero_iff.mp hz) (hs z hz) 0

/-- **The geometric majorant is attained at every prescribed disk point.**
For each $z$ with $|z|<1$, there is a function analytic on the open unit disk with a power
series about zero, all of whose coefficients have modulus one, for which
$|f(z)|=1/(1-|z|)$. The function may depend on the chosen point.

Source: The upper bound is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.11,
p. 162. Attainment at each point by a rotated geometric series is derived here. -/
theorem exists_power_series_attaining_geometric_bound {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ (f : ℂ → ℂ) (c : ℕ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) ∧ (∀ n, ‖c n‖ = 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, HasSum (fun n => c n * t ^ n) (f t)) ∧
      ‖f z‖ = 1 / (1 - ‖z‖) := by
  obtain ⟨u, hu, huz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℝ) := by
    by_cases h : z = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    · exact ⟨(‖z‖ : ℂ) / z, by simp [norm_ne_zero_iff.mpr h], div_mul_cancel₀ _ h⟩
  let f (t : ℂ) := (1 - u * t)⁻¹
  have hnorm (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖u * t‖ < 1 := by
    simpa [norm_mul, hu] using mem_ball_zero_iff.mp ht
  have hden (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : 1 - u * t ≠ 0 := by
    intro he
    have h := hnorm t ht
    rw [← sub_eq_zero.mp he, norm_one] at h
    exact h.false
  refine ⟨f, fun n => u ^ n, ?_, fun n => by simp [norm_pow, hu], ?_, ?_⟩
  · intro t ht
    exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (hden t ht))
  · intro t ht
    simpa [f, mul_pow] using hasSum_geometric_of_norm_lt_one (hnorm t ht)
  · change ‖(1 - u * z)⁻¹‖ = _
    rw [huz, norm_inv, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le), one_div]

end Complex
