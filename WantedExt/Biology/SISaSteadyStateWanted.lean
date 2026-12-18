/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.SISaSteadyStateWanted

open Filter Set
open scoped Topology

/-- The steady-state prevalence of the SISa model with transmission rate `β`, spontaneous
infection rate `α` and recovery rate `γ`: `((β - α - γ) + √((β - α - γ)² + 4 α β)) / (2 β)` for
`β ≠ 0`, and `α / (α + γ)` for `β = 0`. -/
noncomputable def sisaSteadyState (β α γ : ℝ) : ℝ :=
  if β = 0 then α / (α + γ)
  else ((β - α - γ) + Real.sqrt ((β - α - γ) ^ 2 + 4 * α * β)) / (2 * β)

/-- **SISa model: SIS contagion with spontaneous infection has no epidemic threshold.** In the
SISa model in a well-mixed population of constant size, with transmission rate `β ≥ 0`,
recovery rate `γ > 0` and spontaneous infection rate `α > 0`, the prevalence `i = I / N ∈ [0, 1]`
satisfies `i' = q(i)` with `q(i) = β i (1 - i) + α (1 - i) - γ i`. Then:

1. `q` has exactly one zero in `[0, 1]`, the steady-state prevalence `i* = sisaSteadyState β α γ`,
   and `0 < i* < 1`;
2. every solution of `i' = q(i)` on `[0, ∞)` with `i(0) ∈ [0, 1]` converges to `i*`;
3. `i*` increases strictly in `β` (on `[0, ∞)`) and in `α` (on `(0, ∞)`), decreases strictly in
   `γ` (on `(0, ∞)`), and `i* ≥ α / (α + γ)`.

In particular the prevalence is positive for every `β`: there is no threshold below which the
contagion dies out.

Source: A. L. Hill, D. G. Rand, M. A. Nowak and N. A. Christakis, "Infectious disease modeling
of social contagion in networks", PLoS Computational Biology 6 (2010), e1000968, Methods
("Application to social contagion", Equations 1–2) and Results ("General properties of SISa
model"), https://doi.org/10.1371/journal.pcbi.1000968. -/
public theorem_wanted sisa_thresholdless_steadyState (β α γ : ℝ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hγ : 0 < γ) :
    (∀ i ∈ Icc (0 : ℝ) 1,
      β * i * (1 - i) + α * (1 - i) - γ * i = 0 ↔ i = sisaSteadyState β α γ) ∧
    sisaSteadyState β α γ ∈ Ioo (0 : ℝ) 1 ∧
    (∀ x : ℝ → ℝ, x 0 ∈ Icc (0 : ℝ) 1 →
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt x (β * x t * (1 - x t) + α * (1 - x t) - γ * x t) (Ici 0) t) →
      Tendsto x atTop (𝓝 (sisaSteadyState β α γ))) ∧
    StrictMonoOn (fun b => sisaSteadyState b α γ) (Ici 0) ∧
    StrictMonoOn (fun a => sisaSteadyState β a γ) (Ioi 0) ∧
    StrictAntiOn (fun g => sisaSteadyState β α g) (Ioi 0) ∧
    α / (α + γ) ≤ sisaSteadyState β α γ

end WantedExt.Biology.SISaSteadyStateWanted
