/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImpulsiveMosquitoReleases
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for the impulsive limit of short mosquito releases

* Coincident releases combine their doses in `releaseAmount`.
* Inside a pulse of width `ε`, the release rate is the dose divided by `ε`; outside it vanishes.
* `tendsto_pulse_solution` applies to `f = 0` and `g(p) = 1 - p`, the additive-release example:
  the release coordinate then maps `[0, 1)` onto `[0, ∞)`, and the pulse solutions converge.
* All hypotheses hold at once for one release of dose `0`, where the constant `0` is a pulse
  solution for every `ε`.
-/

open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.ImpulsiveMosquitoReleases

open WantedExt.Biology.ImpulsiveMosquitoReleasesWanted

/-- Two releases at time `1` with doses `2` and `3` combine to the dose `5`. -/
example : releaseAmount ![(1 : ℝ), 1, 2] ![2, 3, 5] 1 = 5 := by
  simp [releaseAmount, Fin.sum_univ_three]
  norm_num

/-- A release at time `2` does not count at time `1`. -/
example : releaseAmount ![(2 : ℝ)] ![7] 1 = 0 := by
  simp [releaseAmount]

/-- A dose `1` released over `[0, 1/2]` has rate `2` at `1/4`. -/
example : pulseRate ![(0 : ℝ)] ![1] (1 / 2) (1 / 4) = 2 := by
  simp only [pulseRate, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
    Finset.sum_singleton]
  rw [indicator_of_mem (by norm_num)]
  norm_num

/-- The same pulse has rate `0` at `1`, after it ends. -/
example : pulseRate ![(0 : ℝ)] ![1] (1 / 2) 1 = 0 := by
  simp only [pulseRate, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
    Finset.sum_singleton]
  rw [indicator_of_notMem (by norm_num)]

/-- The additive-release example `f = 0`, `g(p) = 1 - p`: the release coordinate is a bijection
of `[0, 1)` onto `[0, ∞)` and the pulse solutions converge pointwise to the impulsive solution. -/
example {n : ℕ} (times doses : Fin n → ℝ) (htimes : ∀ i, 0 ≤ times i) (hmono : Monotone times)
    (hdoses : ∀ i, 0 ≤ doses i) (pε : ℝ → ℝ → ℝ)
    (hs : ∀ ε, 0 < ε → IsPulseSolution (fun _ => 0) (fun p => 1 - p) times doses 0 ε (pε ε)) :
    BijOn (releaseCoordinate fun p => 1 - p) (Ico (0 : ℝ) 1) (Ici 0) ∧
      ∃ Ginv p : ℝ → ℝ, IsImpulsiveSolution (fun _ => 0) (fun p => 1 - p) times doses 0 Ginv p ∧
        ∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε => pε ε t) (𝓝[>] 0) (𝓝 (p t)) := by
  obtain ⟨hbij, Ginv, p, -, -, hp, -, hlim, -⟩ :=
    tendsto_pulse_solution (fun _ => 0) (fun p => 1 - p) times doses 0 contDiffOn_const
      (contDiff_const.sub contDiff_id).contDiffOn (fun p hp => by linarith [hp.2]) le_rfl rfl
      (by norm_num) ⟨le_rfl, zero_lt_one⟩ htimes hmono hdoses pε hs
  exact ⟨hbij, Ginv, p, hp, hlim⟩

/-- All hypotheses can hold at once: with one release of dose `0` at time `0`, `f = 0`,
`g(p) = 1 - p` and `p₀ = 0`, the constant `0` is a pulse solution for every `ε`, and the impulsive
limit holds with every hypothesis discharged. -/
example : ∃ Ginv p : ℝ → ℝ,
    IsImpulsiveSolution (fun _ => 0) (fun p => 1 - p) ![(0 : ℝ)] ![0] 0 Ginv p ∧
      ∀ t ∈ Ici (0 : ℝ), Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 (p t)) := by
  have hs : ∀ ε, 0 < ε → IsPulseSolution (fun _ => 0) (fun p => 1 - p) ![(0 : ℝ)] ![0] 0 ε
      (fun _ => 0) := fun ε _ =>
    ⟨fun t _ => ⟨le_rfl, zero_le_one⟩, fun t _ => by simp [pulseRate]⟩
  obtain ⟨-, Ginv, p, -, -, hp, -, hlim, -⟩ :=
    tendsto_pulse_solution (fun _ => 0) (fun p => 1 - p) ![(0 : ℝ)] ![0] 0 contDiffOn_const
      (contDiff_const.sub contDiff_id).contDiffOn (fun p hp => by linarith [hp.2]) le_rfl rfl
      (by norm_num) ⟨le_rfl, zero_lt_one⟩ (fun i => by simp)
      (fun i j _ => le_of_eq (congrArg _ (Subsingleton.elim i j))) (fun i => by simp)
      (fun _ _ => 0) hs
  exact ⟨Ginv, p, hp, hlim⟩

end DomainsTest.Biology.Epidemiology.ImpulsiveMosquitoReleases
