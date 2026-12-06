/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Threshold for self-sustained excitation in a mean-field map
-/

@[expose] public section

namespace WantedExt.Biology.ExcitationThresholdWanted

open Filter Topology

/-- The mean-field update of the fraction of excited neurons. -/
noncomputable def excitationMap (z p q : ℝ) : ℝ :=
  1 - (1 - p) ^ (z * q)

/-- The connectivity at the transition to self-sustained excitation. -/
noncomputable def criticalConnectivity (p : ℝ) : ℝ :=
  -1 / Real.log (1 - p)

/-- **Threshold for self-sustained mean-field excitation.** For `z > 0` and `0 < p < 1`,
`excitationMap z p` preserves `[0,1]`, every forward orbit is monotone, and every orbit
converges to a fixed point. At or below the threshold `-z * log (1-p) = 1`, zero is the unique
fixed point in `[0,1]` and attracts every orbit. Above the threshold there are exactly two
fixed points in `[0,1]`: zero repels through uniform expansion on a right-hand neighborhood,
and an interior equilibrium is Lyapunov stable and attracts every positive initial state.
The interior equilibrium satisfies the steady-state power identity and strictly increases
with connectivity at fixed `p`.

The critical connectivity is `-1 / log (1-p)`. The asymptotic refinement is interpreted as
`p → 0⁺`, along which the critical connectivity tends to infinity and
`p - 1 / criticalConnectivity p = O(1 / (criticalConnectivity p)^2)`.

Source: I. Y. Tyukin, D. Iudin, F. Iudin, T. Tyukina, V. Kazantsev, I. Mukhina and A. N. Gorban,
"Simple model of complex dynamics of activity patterns in developing networks of neuronal
cultures", PLOS ONE 14 (2019), e0218304, section "Mean-field dynamic model of neuronal
excitation", Eqs. (2)–(3), Proposition 1 and its Appendix proof.
https://doi.org/10.1371/journal.pone.0218304 -/
public theorem_wanted excitation_threshold (z p : ℝ) (hz : 0 < z)
    (hp : 0 < p) (hp1 : p < 1) :
    Set.MapsTo (excitationMap z p) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1,
      Monotone (fun n : ℕ => (excitationMap z p)^[n] q) ∨
      Antitone (fun n : ℕ => (excitationMap z p)^[n] q)) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      Function.IsFixedPt (excitationMap z p) a ∧
      Tendsto (fun n : ℕ => (excitationMap z p)^[n] q) atTop (𝓝 a)) ∧
    (-z * Real.log (1 - p) ≤ 1 →
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Function.IsFixedPt (excitationMap z p) q ↔ q = 0) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => (excitationMap z p)^[n] q) atTop (𝓝 0))) ∧
    (1 < -z * Real.log (1 - p) → ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        Function.IsFixedPt (excitationMap z p) q ↔ q = 0 ∨ q = a) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 1 < c ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) δ, c * q ≤ excitationMap z p q) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q ∈ Set.Icc (0 : ℝ) 1, |q - a| < δ →
          ∀ n : ℕ, |(excitationMap z p)^[n] q - a| < ε) ∧
      (∀ q ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => (excitationMap z p)^[n] q) atTop (𝓝 a)) ∧
      (1 - a) ^ (1 / a) = (1 - p) ^ z ∧
      (∀ z' a' : ℝ, z < z' → 1 < -z' * Real.log (1 - p) →
        a' ∈ Set.Ioo (0 : ℝ) 1 → Function.IsFixedPt (excitationMap z' p) a' → a < a')) ∧
    (0 < criticalConnectivity p ∧
      (-z * Real.log (1 - p) ≤ 1 ↔ z ≤ criticalConnectivity p)) ∧
    Tendsto criticalConnectivity (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun r : ℝ => r - 1 / criticalConnectivity r)
      (fun r : ℝ => 1 / (criticalConnectivity r) ^ 2)

end WantedExt.Biology.ExcitationThresholdWanted
