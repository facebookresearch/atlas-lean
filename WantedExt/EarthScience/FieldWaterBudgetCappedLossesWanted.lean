/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Field water budget with capped losses -/

namespace WantedExt.EarthScience

/-- Let `P` (precipitation), `I` (irrigation), `Ep` (potential evapotranspiration) and `Rp`
(potential runoff) be continuous nonnegative functions of time, let `τE, τR > 0` be time
constants, `kD ≥ 0` a drainage coefficient and `Sfc ≥ 0` the field capacity. For soil-water
depth `s`, the capped losses are `ETa t s = min (Ep t) (max s 0 / τE)` (actual
evapotranspiration), `RO t s = min (Rp t) (max s 0 / τR)` (runoff) and
`DR s = kD * max (s - Sfc) 0` (drainage), and the field is
`F t s = P t + I t - ETa t s - RO t s - DR s`. A solution is a function `S` with
`S' t = F t (S t)` (two-sided derivative) at every `t ≥ 0`. Then:

1. all losses vanish at zero depth: `ETa t 0 = 0`, `RO t 0 = 0` and `DR 0 = 0`;
2. the field is continuous in time at each fixed depth and globally Lipschitz in depth,
   uniformly in time;
3. for every initial depth `S₀` there is a solution on `[0, ∞)` with `S 0 = S₀`, unique
   forward in time;
4. every solution with `S 0 ≥ 0` stays nonnegative on `[0, ∞)`;
5. for every fixed area `A > 0`, the volume `V t = A * S t` of a solution satisfies
   `V' t = A * F t (S t)` on `[0, ∞)`.

The model allows depth above field capacity and states no crop-yield response.

Sources: R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*,
FAO Irrigation and Drainage Paper 56, 1998, Chapter 8, the soil water stress coefficient
(Equations 80-81) and the root-zone water balance (Equations 85 and 88),
`https://www.fao.org/3/x0490e/x0490e0e.htm`. -/
public theorem_wanted field_water_budget_capped_losses
    (P I Ep Rp : ℝ → ℝ)
    (hPcont : Continuous P) (hPnn : ∀ t, 0 ≤ P t)
    (hIcont : Continuous I) (hInn : ∀ t, 0 ≤ I t)
    (hEpcont : Continuous Ep) (hEpnn : ∀ t, 0 ≤ Ep t)
    (hRpcont : Continuous Rp) (hRpnn : ∀ t, 0 ≤ Rp t)
    {τE τR kD Sfc : ℝ} (hτE : 0 < τE) (hτR : 0 < τR)
    (hkD : 0 ≤ kD) (hSfc : 0 ≤ Sfc) :
    let ETa : ℝ → ℝ → ℝ := fun t s => min (Ep t) (max s 0 / τE)
    let RO : ℝ → ℝ → ℝ := fun t s => min (Rp t) (max s 0 / τR)
    let DR : ℝ → ℝ := fun s => kD * max (s - Sfc) 0
    let F : ℝ → ℝ → ℝ := fun t s => P t + I t - ETa t s - RO t s - DR s
    let IsSol : (ℝ → ℝ) → Prop := fun S => ∀ t, 0 ≤ t → HasDerivAt S (F t (S t)) t
    (∀ t, ETa t 0 = 0 ∧ RO t 0 = 0) ∧
      DR 0 = 0 ∧
      (∀ s, Continuous fun t => F t s) ∧
      (∃ K : NNReal, ∀ t, LipschitzWith K fun s => F t s) ∧
      (∀ S₀, ∃ S : ℝ → ℝ, IsSol S ∧ S 0 = S₀) ∧
      (∀ S₁ S₂, IsSol S₁ → IsSol S₂ → S₁ 0 = S₂ 0 →
        ∀ t, 0 ≤ t → S₁ t = S₂ t) ∧
      (∀ S, IsSol S → 0 ≤ S 0 → ∀ t, 0 ≤ t → 0 ≤ S t) ∧
      ∀ A : ℝ, 0 < A → ∀ S : ℝ → ℝ, IsSol S → ∀ t, 0 ≤ t →
        HasDerivAt (fun s => A * S s) (A * F t (S t)) t

end WantedExt.EarthScience
