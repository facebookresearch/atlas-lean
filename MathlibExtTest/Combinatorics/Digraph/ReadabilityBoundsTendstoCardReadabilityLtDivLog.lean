/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardReadabilityLtDivLog

/-!
# Tests for the scarcity of small readability

Eventually more than half of all relations on at least two labeled vertices have readability
at least a positive logarithmic threshold.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4).
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardReadabilityLtDivLog

open Filter Topology MathlibExt.Combinatorics.Digraph.OverlapReadability

/-- Eventually a majority of relations have large readability. -/
theorem eventually_majority_large_readability :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (2 : ℝ) ^ (n ^ 2) / 2 <
        (Nat.card {G : Fin n → Fin n → Prop //
          c * n / Real.log n ≤ (readability (⟨G⟩ : Digraph (Fin n)) : ℝ)} : ℝ) := by
  classical
  obtain ⟨c, hc, h⟩ := tendsto_card_readability_lt_div_log
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hsmall
  refine ⟨hn, ?_⟩
  let P : (Fin n → Fin n → Prop) → Prop := fun G =>
    (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n
  have htotal : Nat.card (Fin n → Fin n → Prop) = 2 ^ (n ^ 2) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_prop, ← pow_mul, pow_two]
  have hcompl : Nat.card {G // ¬ P G} = 2 ^ (n ^ 2) - Nat.card {G // P G} := by
    rw [← htotal]
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_compl P
  have hle : Nat.card {G // P G} ≤ 2 ^ (n ^ 2) := by
    rw [← htotal]
    exact Finite.card_subtype_le P
  change (Nat.card {G // P G} : ℝ) / 2 ^ (n ^ 2) < 1 / 2 at hsmall
  have hshort := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mp hsmall
  have hlarge : Nat.card {G : Fin n → Fin n → Prop //
      c * n / Real.log n ≤ (readability (⟨G⟩ : Digraph (Fin n)) : ℝ)} =
      Nat.card {G // ¬ P G} := by simp only [P, not_lt]
  rw [hlarge]
  rw [hcompl, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  linarith

end MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardReadabilityLtDivLog
