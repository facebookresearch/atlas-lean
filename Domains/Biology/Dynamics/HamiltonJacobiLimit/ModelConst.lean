/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Slopes
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Grid

/-!
# Model constants

Draft. Continuous functions on the trait circle are bounded and positive ones are bounded below
by a positive constant; the weighted mutation sums over the grid are Riemann sums over integers.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology

namespace ModelConst

theorem exists_le (f : Trait → ℝ) (hf : Continuous f) : ∃ M, ∀ x, f x ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  exact ⟨f x₀, fun x => hx₀ (mem_univ x)⟩

theorem exists_pos_le (f : Trait → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    ∃ c, 0 < c ∧ ∀ x, c ≤ f x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  exact ⟨f x₀, hpos x₀, fun x => hx₀ (mem_univ x)⟩

variable {m : ℕ+}

/-- **Grid sums are integer Riemann sums.** -/
theorem wt_sum_le {K : ℕ} (hK : 1 < K) {G : ℝ → ℝ} {L C : ℝ}
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L * |spacing m * Real.log K * ℓ|)) ≤ C) :
    ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L * |Grid.rep (trait m ℓ)|)) ≤ C := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  obtain ⟨s, hs⟩ := Grid.exists_sum_eq m 0 (fun r => spacing m * Real.log K *
    (G (r * Real.log K) * Real.exp (L * |r * Real.log K|)))
  have h0 : trait m 0 = 0 := by unfold trait; simp
  have hlhs : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L * |Grid.rep (trait m ℓ)|)) =
      ∑ j, spacing m * Real.log K * (G (Grid.rep (trait m j - trait m 0) * Real.log K) *
        Real.exp (L * |Grid.rep (trait m j - trait m 0) * Real.log K|)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h0, sub_zero, abs_mul, abs_of_pos hlogK]
    unfold Slopes.wt; ring_nf
  rw [hlhs, hs]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun ℓ _ => ?_) (hRin s)
  ring_nf

end ModelConst

end WantedExt.Biology.HamiltonJacobiLimitWanted
