/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PolettiImitationEntryExitTendstoSingularOrbitSet

/-!
# Tests for convergence to the singular orbit

A start below the threshold gives a single slow arc. A start above the threshold gives an altered
arc, a transverse exit, and a final normal arc. Both cases construct an entire family of fast
solutions and check orbit convergence and convergence of the terminal susceptible fractions.
-/

namespace DomainsTest.Biology.Epidemiology.PolettiImitationEntryExitTendstoSingularOrbitSet

open Domains.Biology.Epidemiology.PolettiImitationEntryExit
open WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted
open Set Filter
open scoped Topology

/-- Test parameters with threshold (1/4). -/
public noncomputable def params : Params := ⟨2, 1 / 2, 1, 2, 1, 1 / 4⟩

private theorem admissible : params.Admissible := by
  constructor <;> norm_num [params]

/-- The solution family starts at (S_0=1/3, x_0=1/2) and realizes all three convergence claims. -/
private def HasConvergingFastFamily (i : ℝ) (n : ℕ) (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∃ (Sf : ℝ) (Sε Iε xε : ℝ → ℝ → ℝ) (Sfε : ℝ → ℝ),
    Tendsto (S n) atTop (𝓝 Sf) ∧
    (∀ ε, 0 < ε → IsFastSolution params ε (Sε ε) (Iε ε) (xε ε) ∧
      Sε ε 0 = 1 / 3 ∧ Iε ε 0 = i ∧ xε ε 0 = 1 / 2) ∧
    Tendsto (fun ε => Metric.hausdorffEDist ((fun t => (Sε ε t, Iε ε t, xε ε t)) '' Ici 0)
      (singularOrbitSet params (1 / 3) i (1 / 2) n S I τ)) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] 0,
      Tendsto (fun t => (Sε ε t, Iε ε t, xε ε t)) atTop (𝓝 (Sfε ε, 0, 1))) ∧
    Tendsto Sfε (𝓝[>] 0) (𝓝 Sf)

private theorem convergingFamily {i : ℝ} (hi : 0 < i) (hSI : 1 / 3 + i ≤ 1)
    (hne : i ≠ threshold params) {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hs : IsSingularOrbit params (1 / 3) i n S I τ)
    (hdeg : ∀ j < n, I j (τ j) ≠ threshold params)
    (hS : 0 ≤ S n 0) (hI : 0 ≤ I n 0) (hSum : S n 0 + I n 0 ≤ 1) :
    HasConvergingFastFamily i n S I τ := by
  classical
  have hlast : IsSlowLimitSolution params (S n) (I n) (fun _ => 1) := by
    simpa only [hs.sheet_last] using hs.isSlowLimitSolution n le_rfl
  obtain ⟨Sf, hSf, -⟩ := hlast.exists_tendsto (Or.inr rfl) (by norm_num [params])
    admissible.γ_pos hS hI hSum
  obtain ⟨hexists, hconv⟩ := tendsto_singularOrbitSet admissible (x₀ := 1 / 2)
    (by norm_num) hi hSI hne
    (by norm_num) (by norm_num) hs hdeg hSf
  let Z (ε : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
    if he : 0 < ε then
      ((hexists ε he).choose, (hexists ε he).choose_spec.choose,
        (hexists ε he).choose_spec.choose_spec.choose)
    else (0, 0, 0)
  have hZ ε (hε : 0 < ε) : IsFastSolution params ε (Z ε).1 (Z ε).2.1 (Z ε).2.2 ∧
      (Z ε).1 0 = 1 / 3 ∧ (Z ε).2.1 0 = i ∧ (Z ε).2.2 0 = 1 / 2 := by
    simpa only [Z, dite_eq_left hε] using (hexists ε hε).choose_spec.choose_spec.choose_spec
  obtain ⟨hD, F, hF, hF'⟩ := hconv (fun ε => (Z ε).1) (fun ε => (Z ε).2.1) (fun ε => (Z ε).2.2) hZ
  exact ⟨Sf, _, _, _, F, hSf, hZ, hD, hF, hF'⟩

/-- With (I_0=1/8), the initial jump lands on the final sheet. -/
example : ∃ (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ),
    IsSingularOrbit params (1 / 3) (1 / 8) 0 S I τ ∧ HasConvergingFastFamily (1 / 8) 0 S I τ := by
  obtain ⟨S, I, τ, hs⟩ := exists_isSingularOrbit_zero admissible (S₀ := 1 / 3) (I₀ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [threshold, params])
    (by norm_num [params])
  refine ⟨S, I, τ, hs, convergingFamily (by norm_num) (by norm_num)
    (by norm_num [threshold, params]) hs (fun j hj => (Nat.not_lt_zero j hj).elim) ?_ ?_ ?_⟩
  · rw [hs.start.1]
    norm_num
  · rw [hs.start.2]
    norm_num
  · rw [hs.start.1, hs.start.2]
    norm_num

/-- With (I_0=1/3), the first slow arc exits strictly below the threshold. -/
example : ∃ (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ),
    IsSingularOrbit params (1 / 3) (1 / 3) 1 S I τ ∧
    0 < τ 0 ∧ I 0 (τ 0) < threshold params ∧ HasConvergingFastFamily (1 / 3) 1 S I τ := by
  have hic : threshold params < 1 / 3 := by norm_num [threshold, params]
  obtain ⟨S, I, τ, hs⟩ := exists_isSingularOrbit_one admissible (S₀ := 1 / 3) (I₀ := 1 / 3)
    (by norm_num) (by norm_num) hic (by norm_num [params])
  have hsheet : sheet params (1 / 3) 0 = 0 := by norm_num [sheet, threshold, params]
  have hFirst : IsSlowLimitSolution params (S 0) (I 0) (fun _ => 0) := by
    simpa only [hsheet] using hs.isSlowLimitSolution 0 (by norm_num)
  have he := hs.isExitTime 0 Nat.zero_lt_one
  have hS0 : 0 < S 0 0 := by rw [hs.start.1]; norm_num
  have hI0 : 0 < I 0 0 := by rw [hs.start.2]; norm_num
  have hsum : S 0 0 + I 0 0 ≤ 1 := by rw [hs.start.1, hs.start.2]; norm_num
  have hExit := infected_lt_threshold_of_entryExitAltered_eq_zero admissible
    hFirst hS0 hI0 hsum he.1 he.2.1
  have hsir := (isSlowLimitSolution_const_iff params (Or.inl rfl)).mp hFirst
  have ⟨hs', hi', hr⟩ := hsir.nonneg admissible.γ_pos.le hS0.le hI0.le
    (by linarith) he.1.le
  have hstart := hs.succ 0 Nat.zero_lt_one
  refine ⟨S, I, τ, hs, he.1, hExit, convergingFamily (by norm_num) (by norm_num)
    hic.ne' hs (fun j hj => ?_) ?_ ?_ ?_⟩
  · simpa [Nat.lt_one_iff.mp hj] using hExit.ne
  · rw [hstart.1]
    exact hs'
  · rw [hstart.2]
    exact hi'
  · rw [hstart.1, hstart.2]
    change 0 ≤ 1 - S 0 (τ 0) - I 0 (τ 0) at hr
    linarith

end DomainsTest.Biology.Epidemiology.PolettiImitationEntryExitTendstoSingularOrbitSet
