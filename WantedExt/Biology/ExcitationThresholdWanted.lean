/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.MeanFieldExcitation.Threshold
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Threshold for self-sustained excitation in a mean-field map
-/

@[expose] public section

namespace WantedExt.Biology.ExcitationThresholdWanted

open Filter Topology
open Domains.Biology.Neuroscience.MeanFieldExcitation

/-- **Threshold for self-sustained mean-field excitation.** For `z > 0` and `0 < p < 1`, let
`f = step (gain z p)`, the mean-field update of the fraction of excited neurons:
`f q = 1 - exp (-gain z p * q) = 1 - (1 - p)^(z q)`, with `gain z p = -z log (1 - p)`. Then `f`
maps `[0,1]` into itself, and the orbit of each `q ∈ [0,1]` is monotone or antitone and converges
to a fixed point of `f` in `[0,1]`. If `gain z p ≤ 1`, zero is the only fixed point in `[0,1]`
and the orbit of each `q ∈ [0,1]` tends to `0`. If `gain z p > 1`, the fixed points in `[0,1]`
are exactly `0` and some `a ∈ (0,1)`: for some `δ ∈ (0,1)` and `c > 1`, `c q ≤ f q` for
`q ∈ (0, δ)`; `a` is Lyapunov stable for starting points in `[0,1]`, and the orbit of each
`q ∈ (0,1]` tends to `a`; `(1 - a)^(1/a) = (1 - p)^z`; and `a < a'` for each fixed point
`a' ∈ (0,1)` of `step (gain z' p)` with `z < z'` and `1 < gain z' p`. The critical connectivity
`criticalConnectivity p = -1 / log (1 - p)` is positive, and `gain z p ≤ 1` exactly when
`z ≤ criticalConnectivity p`. As `p → 0⁺`, `criticalConnectivity p → ∞` and
`p - 1 / criticalConnectivity p = O(1 / (criticalConnectivity p)^2)`.

Source: I. Y. Tyukin, D. Iudin, F. Iudin, T. Tyukina, V. Kazantsev, I. Mukhina and A. N. Gorban,
"Simple model of complex dynamics of activity patterns in developing networks of neuronal
cultures", PLOS ONE 14 (2019), e0218304, section "Mean-field dynamic model of neuronal
excitation", Eqs. (2)–(3), Proposition 1 and its Appendix proof.
https://doi.org/10.1371/journal.pone.0218304 -/
public theorem_wanted excitation_threshold (z p : ℝ) (hz : 0 < z)
    (hp : 0 < p) (hp1 : p < 1) :
    Set.MapsTo (step (gain z p)) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1,
      Monotone (fun n : ℕ => (step (gain z p))^[n] q) ∨
      Antitone (fun n : ℕ => (step (gain z p))^[n] q)) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      Function.IsFixedPt (step (gain z p)) a ∧
      Tendsto (fun n : ℕ => (step (gain z p))^[n] q) atTop (𝓝 a)) ∧
    (gain z p ≤ 1 →
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Function.IsFixedPt (step (gain z p)) q ↔ q = 0) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => (step (gain z p))^[n] q) atTop (𝓝 0))) ∧
    (1 < gain z p → ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Function.IsFixedPt (step (gain z p)) q ↔ q = 0 ∨ q = a) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 1 < c ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) δ, c * q ≤ step (gain z p) q) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q ∈ Set.Icc (0 : ℝ) 1, |q - a| < δ →
          ∀ n : ℕ, |(step (gain z p))^[n] q - a| < ε) ∧
      (∀ q ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => (step (gain z p))^[n] q) atTop (𝓝 a)) ∧
      (1 - a) ^ (1 / a) = (1 - p) ^ z ∧
      (∀ z' a' : ℝ, z < z' → 1 < gain z' p →
        a' ∈ Set.Ioo (0 : ℝ) 1 → Function.IsFixedPt (step (gain z' p)) a' → a < a')) ∧
    (0 < criticalConnectivity p ∧
      (gain z p ≤ 1 ↔ z ≤ criticalConnectivity p)) ∧
    Tendsto criticalConnectivity (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun r : ℝ => r - 1 / criticalConnectivity r)
      (fun r : ℝ => 1 / (criticalConnectivity r) ^ 2)

end WantedExt.Biology.ExcitationThresholdWanted
