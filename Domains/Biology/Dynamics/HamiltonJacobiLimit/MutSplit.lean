/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Slopes

/-!
# Splitting the mutation sum into a window and a tail

Draft. When the compensator differences across offsets in a window `|y| ≤ R` are controlled by a
linear function `q y` up to `η₀`, the mutation sum is at most `e^{2 c θ + η₀}` times the windowed
sum of `w p e^{q y}`, plus `p̄` times the tail sum of `w e^{L' |y|}`; and at least
`e^{-2 c θ - η₀}` times the windowed sum when the reverse comparison holds.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

namespace MutSplit

variable {m : ℕ+}

/-- The offset coordinate `y = rep (trait ℓ) · log K`. -/
noncomputable def ycoord (K : ℕ) (m : ℕ+) (ℓ : Fin (m : ℕ)) : ℝ :=
  Grid.rep (trait m ℓ) * Real.log K

theorem mutSum_le_split {K : ℕ} (hK : 1 < K) {p : Trait → ℝ} {G : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hG0 : ∀ y, 0 ≤ G y) {pbar L' R q η₀ θ : ℝ} (hpb : ∀ x, p x ≤ pbar) (n : Population m)
    (hn0 : ∀ j, n j ≠ 0)
    (hLip : ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|)
    (Â : Fin (m : ℕ) → ℝ) (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (v : Fin (m : ℕ))
    (hcmp : ∀ ℓ, |ycoord K m ℓ| ≤ R →
      Real.log K * (Â (v + ℓ) - Â v) ≤ q * ycoord K m ℓ + η₀) :
    LogCount.mutSum K m p G n v ≤
      Real.exp (2 * Real.log K * θ + η₀) * ∑ ℓ, (if |ycoord K m ℓ| ≤ R then
        Slopes.wt K m G ℓ * p (trait m (v + ℓ)) * Real.exp (q * ycoord K m ℓ) else 0) +
      pbar * ∑ ℓ, (if |ycoord K m ℓ| ≤ R then 0 else
        Slopes.wt K m G ℓ * Real.exp (L' * |ycoord K m ℓ|)) := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  rw [LogCount.mutSum_eq hK p G n hn0 v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hw := Slopes.wt_nonneg (m := m) hK.le hG0 ℓ
  have hpl := hp (trait m (v + ℓ))
  have h1 := abs_le.1 (hθ (v + ℓ))
  have h2 := abs_le.1 (hθ v)
  change spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) * p (trait m (v + ℓ)) *
    Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v))) ≤ _
  have hwdef : spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) =
    Slopes.wt K m G ℓ := rfl
  rw [hwdef]
  split_ifs with hR
  · rw [mul_zero, add_zero]
    have hc := hcmp ℓ hR
    have hexp : Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v))) ≤
        Real.exp (2 * Real.log K * θ + η₀) * Real.exp (q * ycoord K m ℓ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h1.2 hlogK.le, mul_le_mul_of_nonneg_left h2.1 hlogK.le]
    calc Slopes.wt K m G ℓ * p (trait m (v + ℓ)) *
          Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v)))
        ≤ Slopes.wt K m G ℓ * p (trait m (v + ℓ)) *
          (Real.exp (2 * Real.log K * θ + η₀) * Real.exp (q * ycoord K m ℓ)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hw hpl)
      _ = _ := by ring
  · rw [mul_zero, zero_add]
    have hexp : Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v))) ≤
        Real.exp (L' * |ycoord K m ℓ|) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hLip v ℓ) hlogK.le
      unfold ycoord
      rw [abs_mul, abs_of_pos hlogK]
      nlinarith
    calc Slopes.wt K m G ℓ * p (trait m (v + ℓ)) *
          Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v)))
        ≤ Slopes.wt K m G ℓ * pbar * Real.exp (L' * |ycoord K m ℓ|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpb _) hw) hexp (Real.exp_pos _).le
            (mul_nonneg hw (hpl.trans (hpb _)))
      _ = _ := by ring

theorem mutSum_ge_split {K : ℕ} (hK : 1 < K) {p : Trait → ℝ} {G : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hG0 : ∀ y, 0 ≤ G y) {R q η₀ θ : ℝ} (n : Population m) (hn0 : ∀ j, n j ≠ 0)
    (Â : Fin (m : ℕ) → ℝ) (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (v : Fin (m : ℕ))
    (hcmp : ∀ ℓ, |ycoord K m ℓ| ≤ R →
      q * ycoord K m ℓ - η₀ ≤ Real.log K * (Â (v + ℓ) - Â v)) :
    Real.exp (-(2 * Real.log K * θ) - η₀) * ∑ ℓ, (if |ycoord K m ℓ| ≤ R then
        Slopes.wt K m G ℓ * p (trait m (v + ℓ)) * Real.exp (q * ycoord K m ℓ) else 0) ≤
      LogCount.mutSum K m p G n v := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  rw [LogCount.mutSum_eq hK p G n hn0 v, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hw := Slopes.wt_nonneg (m := m) hK.le hG0 ℓ
  have hpl := hp (trait m (v + ℓ))
  have h1 := abs_le.1 (hθ (v + ℓ))
  have h2 := abs_le.1 (hθ v)
  change _ ≤ spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) *
    p (trait m (v + ℓ)) * Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v)))
  have hwdef : spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) =
    Slopes.wt K m G ℓ := rfl
  rw [hwdef]
  split_ifs with hR
  · have hc := hcmp ℓ hR
    have hexp : Real.exp (-(2 * Real.log K * θ) - η₀) * Real.exp (q * ycoord K m ℓ) ≤
        Real.exp (Real.log K * (exponent K (n (v + ℓ)) - exponent K (n v))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h1.1 hlogK.le, mul_le_mul_of_nonneg_left h2.2 hlogK.le]
    calc Real.exp (-(2 * Real.log K * θ) - η₀) *
          (Slopes.wt K m G ℓ * p (trait m (v + ℓ)) * Real.exp (q * ycoord K m ℓ))
        = Slopes.wt K m G ℓ * p (trait m (v + ℓ)) *
          (Real.exp (-(2 * Real.log K * θ) - η₀) * Real.exp (q * ycoord K m ℓ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg hw hpl)
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg hw hpl) (Real.exp_pos _).le

end MutSplit

end WantedExt.Biology.HamiltonJacobiLimitWanted
