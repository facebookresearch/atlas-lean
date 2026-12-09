/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.NeuralPopulation.Field
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.WilsonCowanConnectomeWanted

open scoped BigOperators ContDiff

/-- A regional state has one real excitatory and one real inhibitory activity per region. -/
abbrev RegionalState (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

/-- `IsTrajectory N F x` holds when the curve `x : ℝ → RegionalState N` solves `x' = F x` at every
real time: for every `t : ℝ` and every region `k`, the excitatory coordinate `s ↦ (x s).1 k` has
derivative `(F (x t)).1 k` at `t`, and the inhibitory coordinate `s ↦ (x s).2 k` has derivative
`(F (x t)).2 k` at `t`. -/
def IsTrajectory (N : ℕ) (F : RegionalState N → RegionalState N)
    (x : ℝ → RegionalState N) : Prop :=
  ∀ (t : ℝ) (k : Fin N),
    HasDerivAt (fun s => (x s).1 k) ((F (x t)).1 k) t ∧
      HasDerivAt (fun s => (x s).2 k) ((F (x t)).2 k) t

/-- **Coupled macroscale Wilson–Cowan connectome model.** For `N ≥ 1` regions, local weights
`cEE, cEI, cIE, cII ≥ 0`, time constants `τE, τI > 0`, refractory constants `rE, rI ≥ 0`, global
coupling `κ ≥ 0`, a structural matrix `C` with `C k j ≥ 0`, inputs `P k, Q k`, and gains `SE, SI`
that are smooth, strictly increasing and `[0, 1]`-valued (no other condition on their shape),
construct the vector field `F` on regional states such that,
for every state `(E, I)` and region `k`,
`τE * (F (E, I)).1 k =
-E k + (1 - rE * E k) * SE (cEE * E k - cEI * I k + κ * ∑ j, C k j * E j + P k)`
and `τI * (F (E, I)).2 k = -I k + (1 - rI * I k) * SI (cIE * E k - cII * I k + Q k)`. The curves
`x` with `IsTrajectory N F x` are then exactly those solving these two equations at every real
time, and at `N = 1`, `κ = 0` the field at a state `(e, i)` is
`((-e + (1 - rE * e) * SE (cEE * e - cEI * i + P k)) / τE,
(-i + (1 - rI * i) * SI (cIE * e - cII * i + Q k)) / τI)`.

Sources: H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory interactions in
localized populations of model neurons", Biophysical Journal 12(1) (1972), 1–24,
https://doi.org/10.1016/S0006-3495(72)86068-5 (excitatory–inhibitory population equations);
G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay,
and noise in resting brain fluctuations", PNAS 106(25) (2009), 10302–10307,
https://doi.org/10.1073/pnas.0901831106 (Wilson–Cowan nodes coupled through structural
connectivity; that model also has transmission delays and noise, which this declaration omits). -/
def_wanted coupled_wilson_cowan_connectome (N : ℕ) (hN : 1 ≤ N)
    (cEE cEI cIE cII τE τI rE rI κ : ℝ)
    (hcEE : 0 ≤ cEE) (hcEI : 0 ≤ cEI) (hcIE : 0 ≤ cIE) (hcII : 0 ≤ cII)
    (hτE : 0 < τE) (hτI : 0 < τI)
    (hrE : 0 ≤ rE) (hrI : 0 ≤ rI) (hκ : 0 ≤ κ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : ∀ k j, 0 ≤ C k j)
    (P Q : Fin N → ℝ) (SE SI : ℝ → ℝ)
    (hSE_smooth : ContDiff ℝ ∞ SE) (hSI_smooth : ContDiff ℝ ∞ SI)
    (hSE_increasing : StrictMono SE) (hSI_increasing : StrictMono SI)
    (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1)
    (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1) :
    { F : RegionalState N → RegionalState N //
      (∀ (E I : Fin N → ℝ) (k : Fin N),
        τE * (F (E, I)).1 k =
          -E k + (1 - rE * E k) *
            SE (cEE * E k - cEI * I k + κ * ∑ j, C k j * E j + P k) ∧
        τI * (F (E, I)).2 k =
          -I k + (1 - rI * I k) * SI (cIE * E k - cII * I k + Q k)) ∧
      (∀ x : ℝ → RegionalState N,
        IsTrajectory N F x ↔ ∀ (t : ℝ) (k : Fin N),
          HasDerivAt (fun s => (x s).1 k)
            ((-(x t).1 k + (1 - rE * (x t).1 k) *
              SE (cEE * (x t).1 k - cEI * (x t).2 k +
                κ * ∑ j, C k j * (x t).1 j + P k)) / τE) t ∧
          HasDerivAt (fun s => (x s).2 k)
            ((-(x t).2 k + (1 - rI * (x t).2 k) *
              SI (cIE * (x t).1 k - cII * (x t).2 k + Q k)) / τI) t) ∧
      (N = 1 → κ = 0 → ∀ (e i : ℝ),
        F ((fun _ => e), (fun _ => i)) =
          ((fun k => (-e + (1 - rE * e) * SE (cEE * e - cEI * i + P k)) / τE),
           (fun k => (-i + (1 - rI * i) * SI (cIE * e - cII * i + Q k)) / τI))) }

end WantedExt.Biology.WilsonCowanConnectomeWanted
