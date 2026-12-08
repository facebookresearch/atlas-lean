/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.StrongTetherObstacleDensityWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Basic.Real.Sign

@[expose] public section

namespace WantedExt.Biology.ObstacleInducedAttractionWanted

open Filter MeasureTheory
open scoped Convolution Topology

noncomputable def forceKernel (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else deriv φ x

noncomputable def effectivePotential (φ : ℝ → ℝ) : ℝ → ℝ :=
  forceKernel φ ⋆ forceKernel φ

/-- **Obstacle-induced short-range attraction between self-propelled particles.**
For an even microscopic potential, its classical derivative off zero is
`varphi (|x|) * Real.sign x`. The force kernel is assigned the value zero at zero;
no differentiability of the microscopic potential there is required. The radial
profile is continuous on `[0, ∞)` and differentiable within `[0, rI)`, with
bounded derivative `derivWithin varphi (Set.Ico 0 rI)` on that interval and nonzero
right-hand value at zero. No differentiability at `rI` is required, so a kink at
the support endpoint is allowed. In particular, the linear-force profile of
Example 1, proportional to `rI - r` on `[0, rI]` and zero afterward, is admitted
for every nonzero proportionality constant.

The interaction radius `rI > 0` is interpreted as the actual support endpoint:
the profile vanishes for `r > rI` and is strictly nonzero for `0 ≤ r < rI`.
On this latter interval the profile and its derivative within `[0, rI)` have
constant strictly opposite signs. Continuity forces the profile to vanish at
`rI`; no strict sign condition is imposed there. This makes the radius convention
explicit, since support containment alone permits a smaller support and does not
imply strict repulsion throughout `(rI, 2 * rI)`.

The effective potential `W = φ' ⋆ φ'` is even, continuous, continuously
differentiable off zero, and supported in `[-2 * rI, 2 * rI]`. Its derivative
tends to `2 * varphi 0 ^ 2 > 0` from the right at zero and is negative on
`(rI, 2 * rI)`. Replacing `φ` by `-φ` leaves `W` unchanged.

Source: P. Aceves-Sanchez, P. Degond, E. E. Keaveny, A. Manhart,
S. Merino-Aceituno and D. Peurichard, "Large-scale dynamics of self-propelled
particles moving through obstacles: model derivation and pattern formation",
Bulletin of Mathematical Biology 82 (2020), 129, Lemma 3,
https://doi.org/10.1007/s11538-020-00805-z. -/
public theorem_wanted obstacle_induced_short_range_attraction
    (φ varphi : ℝ → ℝ) (rI : ℝ) (hrI : 0 < rI)
    (hφeven : ∀ x, φ (-x) = φ x)
    (hφderiv : ∀ x, x ≠ 0 → HasDerivAt φ (varphi |x| * Real.sign x) x)
    (hvarphi_cont : ContinuousOn varphi (Set.Ici 0))
    (hvarphi_diff : DifferentiableOn ℝ varphi (Set.Ico 0 rI))
    (hvarphi_bdd : ∃ C : ℝ, ∀ r ∈ Set.Ico 0 rI,
      |derivWithin varphi (Set.Ico 0 rI) r| ≤ C)
    (hvarphi_zero : varphi 0 ≠ 0)
    (hvarphi_support : ∀ r, rI < r → varphi r = 0)
    (hvarphi_sign :
      (∀ r ∈ Set.Ico 0 rI,
        0 < varphi r ∧ derivWithin varphi (Set.Ico 0 rI) r < 0) ∨
      (∀ r ∈ Set.Ico 0 rI,
        varphi r < 0 ∧ 0 < derivWithin varphi (Set.Ico 0 rI) r)) :
    let W := effectivePotential φ
    (∀ x, W (-x) = W x) ∧
    Continuous W ∧
    ContDiffOn ℝ 1 W ({0}ᶜ : Set ℝ) ∧
    Function.support W ⊆ Set.Icc (-2 * rI) (2 * rI) ∧
    Tendsto (deriv W) (𝓝[Set.Ioi 0] 0) (𝓝 (2 * varphi 0 ^ 2)) ∧
    0 < 2 * varphi 0 ^ 2 ∧
    (∀ x ∈ Set.Ioo rI (2 * rI), deriv W x < 0) ∧
    effectivePotential (fun x => -φ x) = W

end WantedExt.Biology.ObstacleInducedAttractionWanted
