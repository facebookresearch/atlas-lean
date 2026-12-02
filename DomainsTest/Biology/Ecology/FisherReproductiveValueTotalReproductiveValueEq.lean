/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq

/-!
# Tests for Fisher's theorem on total reproductive value

These corollaries check birth compatibility at zero, preservation of a nonzero total
reproductive value at positive times, and evolution between two nonnegative times.

Sources: R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press (1930),
ch. II, "Reproductive value", pp. 27–30.
-/

open MeasureTheory Set Real
open Domains.Biology.Ecology.FisherReproductiveValue
open Domains.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq

namespace DomainsTest.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq

example {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t)
    (hinitial : 0 < ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x) :
    n 0 0 = (∫ x in Icc 0 ω, b x * n x 0) ∧
      0 < ∫ x in Icc 0 ω, n x 1 * reproductiveValue l b r x := by
  refine ⟨hbirth 0 le_rfl, ?_⟩
  rw [totalReproductiveValue_eq h n hn hchar hbirth 1 zero_le_one]
  exact mul_pos (exp_pos _) hinitial

example {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t)
    (hinitial : (∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x) ≠ 0) :
    (∫ x in Icc 0 ω, n x (ω + 1) * reproductiveValue l b r x) ≠ 0 := by
  have ht : 0 ≤ ω + 1 := le_trans h.pos_omega.le (le_add_of_nonneg_right zero_le_one)
  rw [totalReproductiveValue_eq h n hn hchar hbirth (ω + 1) ht]
  exact mul_ne_zero (exp_ne_zero _) hinitial

example {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ x in Icc 0 ω, n x (t + s) * reproductiveValue l b r x =
      exp (r * s) * ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x := by
  rw [totalReproductiveValue_eq h n hn hchar hbirth (t + s) (add_nonneg ht hs),
    totalReproductiveValue_eq h n hn hchar hbirth t ht]
  rw [mul_add, exp_add, mul_left_comm, mul_assoc]

end DomainsTest.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq
