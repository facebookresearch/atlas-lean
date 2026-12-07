/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExponentialVersusFactorialExistsIterateFactorialEqIterateRpowTen

/-!
# Tests for iterated factorials as base-10 power towers

For the starting value `4`, the seeds representing the factorial iterates converge to a limit
in `(1, 10]`, and towers at that limit eventually strictly exceed the factorial iterates.
For the starting value `5`, rescaling the asymptotic ratio by `log 10` gives limit `1`.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 5 (`jis-2025-25.2.8-thm-5`).
-/

namespace MathlibExtTest.Analysis.ExponentialVersusFactorialExistsIterateFactorialEqIterateRpowTen

open Filter Topology

example : ∃ ℓ : ℤ, ∃ N : ℕ, ∃ c : ℕ → ℝ, ∃ L : ℝ,
    (∀ n ≥ N, ((Nat.factorial^[n] 4 : ℕ) : ℝ) =
      (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
    Tendsto c atTop (𝓝 L) ∧ 1 < L ∧ L ≤ 10 := by
  obtain ⟨ℓ, N, _, c, L, hb, hm, ht, _⟩ :=
    MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten (k := 4) (by decide)
  have hle : c N ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (eventually_atTop.mpr ⟨N, fun n hn => hm.monotoneOn (by simp) hn hn⟩)
  have hup : L ≤ 10 := le_of_tendsto ht
    (eventually_atTop.mpr ⟨N, fun n hn => (hb n hn).2.2.1⟩)
  exact ⟨ℓ, N, c, L, fun n hn => (hb n hn).2.2.2, ht,
    (hb N le_rfl).2.1.trans_le hle, hup⟩

example : ∃ ℓ : ℤ, ∃ N : ℕ, ∃ L : ℝ, ∀ n ≥ N,
    ((Nat.factorial^[n] 4 : ℕ) : ℝ) <
      (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] L := by
  obtain ⟨ℓ, N, _, c, L, hb, hm, ht, _⟩ :=
    MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten (k := 4) (by decide)
  refine ⟨ℓ, N, L, ?_⟩
  intro n hn
  have hle : c (n + 1) ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (eventually_atTop.mpr ⟨n + 1, fun m hm' =>
      hm.monotoneOn (by simp; omega) (by simp; omega) hm'⟩)
  have hlt : c n < L :=
    (hm hn (by simp; omega) (Nat.lt_succ_self n)).trans_le hle
  rw [(hb n hn).2.2.2]
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 10)).iterate _ hlt

example : ∃ ℓ : ℤ, ∃ L : ℝ,
    Tendsto (fun n : ℕ => Real.log 10 *
      ((fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] L /
        (((Nat.factorial^[n] 5 : ℕ) : ℝ) * Real.log ((Nat.factorial^[n] 5 : ℕ) : ℝ))))
      atTop (𝓝 1) := by
  obtain ⟨ℓ, _, _, _, L, _, _, _, hr⟩ :=
    MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten (k := 5) (by decide)
  have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  refine ⟨ℓ, L, ?_⟩
  simpa only [one_div, mul_inv_cancel₀ hlog] using hr.const_mul (Real.log 10)

end MathlibExtTest.Analysis.ExponentialVersusFactorialExistsIterateFactorialEqIterateRpowTen
