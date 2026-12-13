/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SchistosomiasisCycle

/-!
# Threshold of the human–snail schistosomiasis cycle

The disease-free stability threshold of the six-compartment model in
`Domains.Biology.Epidemiology.SchistosomiasisCycle`, and its treatment elasticity.
-/

@[expose] public section

namespace WantedExt.Biology.SchistosomiasisThresholdWanted

open Domains.Biology.Epidemiology.SchistosomiasisCycle

/-- **Human–snail schistosomiasis threshold.** For strictly positive parameters, the
disease-free state is an equilibrium. It is locally asymptotically stable relative to the
nonnegative states when `R_B < 1`, and is not Lyapunov stable relative to them when `R_B > 1`.
For `R_B < 1` it is globally asymptotically stable on `feasibleRegion`, including its boundary;
forward existence and invariance of the region are part of global stability. Varying only the
treatment rate gives elasticity `(ω / R_B) ∂R_B/∂ω = -ω / (2 (μ_H + ω + d_B)) < 0`.

Source: S. Mushayabasa and C. P. Bhunu, "Modeling schistosomiasis and HIV/AIDS codynamics",
Computational and Mathematical Methods in Medicine (2011), article 846174, Sections 3.2–3.3,
Equations (24)–(29), (31), Theorems 3–5, https://doi.org/10.1155/2011/846174. -/
theorem_wanted diseaseFree_threshold (p : Params) (hp : p.Positive) :
    field p (diseaseFree p) = 0 ∧
    (RB p < 1 → LocallyAsymptoticallyStable p nonnegative (diseaseFree p)) ∧
    (1 < RB p → ¬ LyapunovStable p nonnegative (diseaseFree p)) ∧
    (RB p < 1 → GloballyAsymptoticallyStable p (feasibleRegion p) (diseaseFree p)) ∧
    HasDerivAt (fun ω : ℝ => RB {p with ω := ω})
      (-(RB p) / (2 * (p.μH + p.ω + p.dB))) p.ω ∧
    p.ω / RB p * deriv (fun ω : ℝ => RB {p with ω := ω}) p.ω =
      -(p.ω / (2 * (p.μH + p.ω + p.dB))) ∧
    -(p.ω / (2 * (p.μH + p.ω + p.dB))) < 0

end WantedExt.Biology.SchistosomiasisThresholdWanted
