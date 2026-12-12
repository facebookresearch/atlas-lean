/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling

/-!
# Tests for the SARS-CoV-2 within-host model with density-dependent innate killing

Along a solution with nonnegative parameters the target cells never exceed their initial level
`10⁷`. In the target-cell-limited model with `β = π = γ = δ = 1`, an infection-free state with
`S₀ = 4` has a growing mode (`β π S₀ / (γ δ) = 4`) and one with `S₀ = 1` has none (the
threshold value `1` is excluded). With `k = 0` the innate killing rate is constant, so it is not
strictly increasing.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling

open Domains.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling Set Matrix

/-- Along a solution, `S(t) ≤ S(0) = 10⁷` for every `t ≥ 0`. -/
example {β π γ δ k m r φ ω q δE : ℝ} {S I V M₁ M₂ E : ℝ → ℝ}
    (h : IsSolution β π γ δ k m r φ ω q δE S I V M₁ M₂ E)
    (hβ : 0 ≤ β) (hπ : 0 ≤ π) (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hφ : 0 ≤ φ) (hq : 0 ≤ q)
    (t : ℝ) (ht : 0 ≤ t) : S t ≤ 10 ^ 7 := by
  have hanti := (h.nonneg hβ hπ hγ hk hφ hq).2
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  rwa [h.1.1] at this

/-- Above the threshold there is a growing mode. -/
example : ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
    !![-(1 : ℝ), 1 * 4; 1, -1] *ᵥ v = ρ • v :=
  (exists_pos_eigenvector_iff one_pos one_pos).2 (by norm_num)

/-- At the threshold value `β π S₀ / (γ δ) = 1` there is no growing mode. -/
example : ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
    !![-(1 : ℝ), 1 * 1; 1, -1] *ᵥ v = ρ • v := by
  rw [exists_pos_eigenvector_iff one_pos one_pos]
  norm_num

/-- With `k > 0` the per-cell innate killing rate increases with the infected-cell density. -/
example : StrictMonoOn (fun x : ℝ => 3 * x ^ (1 / 2 : ℝ)) (Ici 0) :=
  strictMonoOn_innateKillingRate (by norm_num) (by norm_num)

/-- With `k = 0` the per-cell innate killing rate is the constant `δ`, so it is not strictly
increasing. -/
example : ¬ StrictMonoOn (fun x : ℝ => 3 * x ^ (0 : ℝ)) (Ici 0) := by
  intro h
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  simp at this

end DomainsTest.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling
