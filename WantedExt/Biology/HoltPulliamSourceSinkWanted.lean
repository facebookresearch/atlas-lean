/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace WantedExt.Biology.HoltPulliamSourceSinkWanted

open Filter Topology

noncomputable def theta (s2 d12 d21 : ℝ) : ℝ :=
  d12 * s2 / (s2 + d21)

noncomputable def eqSource (r1 K1 s2 d12 d21 : ℝ) : ℝ :=
  K1 * (1 - d12 * s2 / (r1 * (s2 + d21)))

noncomputable def eqSink (r1 K1 s2 d12 d21 : ℝ) : ℝ :=
  d12 / (s2 + d21) * eqSource r1 K1 s2 d12 d21

structure IsSolution (r1 K1 s2 d12 d21 : ℝ) (N1 N2 : ℝ → ℝ) : Prop where
  hasDerivAt_source : ∀ t, 0 ≤ t →
    HasDerivAt N1 (r1 * N1 t * (1 - N1 t / K1) - d12 * N1 t + d21 * N2 t) t
  hasDerivAt_sink : ∀ t, 0 ≤ t →
    HasDerivAt N2 (-s2 * N2 t + d12 * N1 t - d21 * N2 t) t

def IsEquilibrium (r1 K1 s2 d12 d21 N1 N2 : ℝ) : Prop :=
  r1 * N1 * (1 - N1 / K1) - d12 * N1 + d21 * N2 = 0 ∧
    -s2 * N2 + d12 * N1 - d21 * N2 = 0

/-- **Source–sink persistence threshold.** In the continuous-time Holt–Pulliam two-patch
source–sink model `N1' = r1 * N1 * (1 - N1 / K1) - d12 * N1 + d21 * N2`,
`N2' = -s2 * N2 + d12 * N1 - d21 * N2` (a solution satisfies both equations at every `t ≥ 0`;
an equilibrium makes both right-hand sides vanish), with logistic source growth `r1 > 0`,
carrying capacity `K1 > 0`, sink mortality `s2 > 0`, emigration `d12 > 0` and return dispersal
`d21 ≥ 0`, the critical source-loss rate `θ = d12 * s2 / (s2 + d21)` is positive.
If `r1 ≤ θ`, the origin is the
unique nonnegative equilibrium and attracts every solution starting in the nonnegative
quadrant. If `r1 > θ`, there is a unique strictly positive equilibrium with
`N1* = K1 * (1 - d12 * s2 / (r1 * (s2 + d21)))` and `N2* = d12 / (s2 + d21) * N1*`. When
`d21 > 0` it is globally asymptotically stable on the quadrant minus the origin; when
`d21 = 0` it attracts every solution with `N1 0 > 0`, while solutions starting on the axis
`N1 = 0` stay there and decay exponentially to the origin. When
`s2 * (1 + d12 / (s2 + d21)) < r1`, total abundance exceeds carrying capacity,
`N1* + N2* > K1`. Trajectories in `[0, ∞)^2` are solutions starting there; `-s2 < 0` is
`hs2`.

Sources: R. D. Holt, "Population dynamics in two-patch environments: Some anomalous
consequences of an optimal habitat distribution", Theoretical Population Biology 28(2)
(1985), 181–208, Sec. 2, https://doi.org/10.1016/0040-5809(85)90027-9; H. R. Pulliam,
"Sources, Sinks, and Population Regulation", The American Naturalist 132(5) (1988),
652–661, Sec. "A Simple Model" (the discrete-time source–sink framework; background for
the continuous-time model above), https://doi.org/10.1086/284880. -/
theorem_wanted source_sink_persistence_threshold
    (r1 K1 s2 d12 d21 : ℝ)
    (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2) (hd12 : 0 < d12) (hd21 : 0 ≤ d21) :
    0 < theta s2 d12 d21 ∧
    (r1 ≤ theta s2 d12 d21 →
      IsEquilibrium r1 K1 s2 d12 d21 0 0 ∧
      (∀ N1 N2 : ℝ, 0 ≤ N1 → 0 ≤ N2 →
        IsEquilibrium r1 K1 s2 d12 d21 N1 N2 → N1 = 0 ∧ N2 = 0) ∧
      ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
        0 ≤ N1 0 → 0 ≤ N2 0 →
        Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (0, 0))) ∧
    (r1 > theta s2 d12 d21 →
      ∃ N1s N2s : ℝ, 0 < N1s ∧ 0 < N2s ∧
        N1s = eqSource r1 K1 s2 d12 d21 ∧
        N2s = eqSink r1 K1 s2 d12 d21 ∧
        IsEquilibrium r1 K1 s2 d12 d21 N1s N2s ∧
        (∀ M1 M2 : ℝ, 0 < M1 → 0 < M2 →
          IsEquilibrium r1 K1 s2 d12 d21 M1 M2 → M1 = N1s ∧ M2 = N2s) ∧
        (0 < d21 →
          (∀ ε > 0, ∃ δ > 0, ∀ N1 N2 : ℝ → ℝ,
            IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 ≤ N1 0 → 0 ≤ N2 0 → (N1 0, N2 0) ≠ (0, 0) →
            dist (N1 0, N2 0) (N1s, N2s) < δ →
            ∀ t, 0 ≤ t → dist (N1 t, N2 t) (N1s, N2s) < ε) ∧
          ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 ≤ N1 0 → 0 ≤ N2 0 → (N1 0, N2 0) ≠ (0, 0) →
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (N1s, N2s))) ∧
        (d21 = 0 →
          (∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 < N1 0 → 0 ≤ N2 0 →
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (N1s, N2s))) ∧
          ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            N1 0 = 0 → 0 ≤ N2 0 →
            (∀ t, 0 ≤ t → N1 t = 0) ∧
            (∀ t, 0 ≤ t → N2 t = N2 0 * Real.exp (-(s2 + d21) * t)) ∧
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (0, 0))) ∧
        (s2 * (1 + d12 / (s2 + d21)) < r1 → N1s + N2s > K1))

end WantedExt.Biology.HoltPulliamSourceSinkWanted
