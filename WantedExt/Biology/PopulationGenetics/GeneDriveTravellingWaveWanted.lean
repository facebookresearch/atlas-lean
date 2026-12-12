/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.GeneDriveDemographicFeedback
public import MathlibExt.Analysis.ODE.PlanarShooting.LogisticProfile
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Nonexistence of nontrivial gene-drive travelling waves

For the gene-drive model with demographic feedback, with fitness cost `s > 1/2` and wild-type
intrinsic growth rate `0 < r ≤ (2s - 1) / (2(1 - s))`, every travelling wave of the
frequency and total-density equations has zero drive frequency, its total density is then a
Fisher–KPP front of speed at least `2√r`, and the drive density of every solution of the
density equations that is continuous up to time zero, with positive initial wild-type density,
goes extinct uniformly in space.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Article 67, Definition 1.1, Theorem 1.1,
Proposition 2.1 and Corollary 2.2, https://doi.org/10.1007/s00285-021-01702-2.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.GeneDriveTravellingWaveWanted

open Filter Topology
open WantedExt.Biology.GeneDriveDemographicFeedbackWanted
open MathlibExt.Biology.Dynamics.FisherKPP

/-- A travelling wave of speed `c` of the gene-drive model with demographic feedback, with
intrinsic growth rate `r` and fitness cost `s`, in frequency and total-density form: the
functions `(t, x) ↦ P (x - c * t)` and `(t, x) ↦ N (x - c * t)` solve the frequency and
total-density equations `IsFrequencySolution r s` (drive frequency `p` and total density
`n`), the profiles `P` and `N` are nonnegative and bounded, `P` is monotone (nondecreasing),
`N` is strictly decreasing, and `P z → 0` and `N z → 1` as `z → -∞`.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Article 67, Definition 1.1,
https://doi.org/10.1007/s00285-021-01702-2. -/
def IsTravellingWave (r s c : ℝ) (P N : ℝ → ℝ) : Prop :=
  IsFrequencySolution r s (fun t x => P (x - c * t)) (fun t x => N (x - c * t)) ∧
    (∀ z, 0 ≤ P z ∧ 0 ≤ N z) ∧ BddAbove (Set.range P) ∧ BddAbove (Set.range N) ∧
    Monotone P ∧ StrictAnti N ∧ Tendsto P atBot (𝓝 0) ∧ Tendsto N atBot (𝓝 1)

/-- **Nonexistence of nontrivial gene-drive travelling waves.** In the gene-drive model with
demographic feedback, let the fitness cost satisfy `s > 1/2` and the wild-type intrinsic
growth rate satisfy `0 < r ≤ (2 * s - 1) / (2 * (1 - s))`. Then:

* every travelling wave `IsTravellingWave r s c P N`, of any speed `c`, is trivial: `P = 0`;
  its total-density profile `N`, with derivative `deriv N`, is then a front
  `IsFront 1 r c N (deriv N)` of the Fisher–KPP equation `∂ₜu = ∂ₓₓu + r * u * (1 - u)`,
  and `2 * √r ≤ c`;
* for every solution `IsDensitySolution r s D O` of the drive and wild-type density
  equations that is continuous on `[0, ∞) × ℝ` and has `O 0 x > 0` for every `x`, the drive
  density `D t x` tends to `0` as `t → ∞`, uniformly in `x`.

Solutions of the density equations are read as classical solutions on `t > 0` that are
continuous up to `t = 0`. The hypotheses `_hs`, `_hO` and `_hO₀` restate the source's;
`hr` and `hrs` imply `1 / 2 < s`. The source's Proposition 2.1 also assumes that `D 0` is
not identically zero; it does not prove the case `D 0 = 0`.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Article 67, Theorem 1.1, Proposition 2.1 (item 1) and
Corollary 2.2, https://doi.org/10.1007/s00285-021-01702-2. -/
public theorem_wanted geneDrive_travellingWave_trivial (r s : ℝ) (_hs : 1 / 2 < s) (hr : 0 < r)
    (hrs : r ≤ (2 * s - 1) / (2 * (1 - s))) :
    (∀ (c : ℝ) (P N : ℝ → ℝ), IsTravellingWave r s c P N →
      P = 0 ∧ IsFront 1 r c N (deriv N) ∧ 2 * √r ≤ c) ∧
    ∀ D O : ℝ → ℝ → ℝ, IsDensitySolution r s D O →
      ContinuousOn (Function.uncurry D) (Set.Ici 0 ×ˢ Set.univ) →
      ∀ (_hO : ContinuousOn (Function.uncurry O) (Set.Ici 0 ×ˢ Set.univ))
        (_hO₀ : ∀ x, 0 < O 0 x),
      TendstoUniformly D (fun _ => 0) atTop

end WantedExt.Biology.PopulationGenetics.GeneDriveTravellingWaveWanted
