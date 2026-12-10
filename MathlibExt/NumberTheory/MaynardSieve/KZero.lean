/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs

/-!
# Maynard's sieve asymptotics with no shifts

The case `k = 0` of Maynard's Proposition 4.1: with no shifts the sieve sums are trivial.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Proposition 4.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **`I_k` of a smooth Maynard profile is positive.** If `F` is a smooth Maynard profile in
dimension `k`, then `I_k(F) = ∫_{[0,1]^k} F² > 0`. -/
theorem maynardI_pos_of_isSmoothMaynardProfile {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F) :
    0 < maynardI k F :=
  lt_of_le_of_ne (MeasureTheory.integral_nonneg fun x => sq_nonneg (F x)) (Ne.symm hF.2.2)

/-- **Maynard's sieve asymptotics without shifts.** For the empty set of shifts (`k = 0`), every
smooth Maynard profile `F` and every `θ, δ`, the weights `w_N(n) = 1` and the normalisation
`B(N) = N / I_0(F)` satisfy `S₁ / B → I_0(F)` and `S₂ / B = 0 → (θ/2 - δ) · 0`, as in the case
`k = 0` of Maynard's Proposition 4.1 (*Small gaps between primes*, arXiv:1311.4600v3). -/
theorem maynardAsymptotics_zero (θ δ : ℝ) (H : Finset ℕ) (hH : H.card = 0)
    (F : (Fin 0 → ℝ) → ℝ) (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile 0 F) :
    ∃ (w : ℕ → ℕ → ℝ) (B : ℕ → ℝ), (∀ N n, 0 ≤ w N n) ∧ (∀ᶠ N in atTop, 0 < B N) ∧
      Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), w N n) / B N) atTop
        (𝓝 (maynardI 0 F)) ∧
      Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount H n : ℝ) * w N n) / B N)
        atTop (𝓝 ((θ / 2 - δ) * ∑ m, maynardJ 0 m F)) := by
  have hI := maynardI_pos_of_isSmoothMaynardProfile hF
  have hH0 : H = ∅ := Finset.card_eq_zero.mp hH
  refine ⟨fun _ _ => 1, fun N => N / maynardI 0 F, fun _ _ => zero_le_one, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hcard : (∑ n ∈ Finset.Ico N (2 * N), (1 : ℝ)) = N := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      push_cast [show 2 * N - N = N by omega]
      ring
    rw [hcard]
    field_simp
  · simp [hH0, primeShiftCount]

end MathlibExt.NumberTheory.MaynardSieve
