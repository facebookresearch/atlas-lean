/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LinearizedInstability

/-!
# Threshold stability of tree–grass fire equilibria

The rainfall-dependent model at fixed rainfall, with stability relative to nonnegative biomass.
-/

@[expose] public section

namespace WantedExt.Biology.TreeGrassFireThresholdStabilityWanted

open Filter
open scoped Topology

/-- Biomass coordinates: `0` is grass and `1` is trees, with the sup norm. -/
abbrev State := Fin 2 → ℝ

/-- Model parameters at a fixed mean annual rainfall `W`: `rainfall` `W`; for grass (`0`) and trees
(`1`), maximum growth rates `γ_X`, rainfall half-saturation constants `b_X`, carrying capacities
`K_X` at `W` and mortality rates `δ_X`; the tree-on-grass interaction `η_TG` (negative values denote
facilitation); the grass fire loss `λ_fG`; minimum and maximum tree fire sensitivities `λ_fT^min`,
`λ_fT^max`; the fire intensity scale `α`; the sensitivity decay rate `p`; and the targeted fire
frequency `f`. -/
structure Params where
  /-- Mean annual rainfall. -/
  rainfall : ℝ
  /-- Maximum growth rates. -/
  growthMax : Fin 2 → ℝ
  /-- Rainfall half-saturation constants. -/
  halfSaturation : Fin 2 → ℝ
  /-- Carrying capacities at this rainfall. -/
  capacity : Fin 2 → ℝ
  /-- Biomass mortality rates. -/
  mortality : Fin 2 → ℝ
  /-- Tree-on-grass interaction, with negative values denoting facilitation. -/
  interaction : ℝ
  /-- Grass biomass loss per fire. -/
  grassFireLoss : ℝ
  /-- Minimum tree fire sensitivity. -/
  treeFireMin : ℝ
  /-- Maximum tree fire sensitivity. -/
  treeFireMax : ℝ
  /-- Grass biomass scale for fire intensity. -/
  fireScale : ℝ
  /-- Decay rate of tree fire sensitivity with tree biomass. -/
  sensitivityDecay : ℝ
  /-- Targeted fire frequency. -/
  fireFrequency : ℝ

/-- Physical sign and order conditions: `W > 0`; `γ_X > 0`, `b_X > 0` and `K_X > 0` for grass and
trees; `δ_G ≥ 0` and `δ_T > 0`; `δ_G + λ_fG f > 0`; `λ_fG ≥ 0`; `0 ≤ λ_fT^min ≤ λ_fT^max`; `α > 0`;
`p > 0`; `f ≥ 0`. -/
def Params.IsPhysical (p : Params) : Prop :=
  0 < p.rainfall ∧ (∀ i, 0 < p.growthMax i) ∧ (∀ i, 0 < p.halfSaturation i) ∧
    (∀ i, 0 < p.capacity i) ∧ 0 ≤ p.mortality 0 ∧ 0 < p.mortality 1 ∧
    0 < p.mortality 0 + p.grassFireLoss * p.fireFrequency ∧
    0 ≤ p.grassFireLoss ∧ 0 ≤ p.treeFireMin ∧ p.treeFireMin ≤ p.treeFireMax ∧
    0 < p.fireScale ∧ 0 < p.sensitivityDecay ∧ 0 ≤ p.fireFrequency

/-- Rainfall-dependent growth `g_X(W) = γ_X W / (b_X + W)`. -/
noncomputable def growth (p : Params) (i : Fin 2) : ℝ :=
  p.growthMax i * p.rainfall / (p.halfSaturation i + p.rainfall)

/-- Fire intensity `ω(G) = G² / (G² + α²)`, with `α` the fire intensity scale. -/
noncomputable def fireIntensity (p : Params) (G : ℝ) : ℝ :=
  G ^ 2 / (G ^ 2 + p.fireScale ^ 2)

/-- Tree fire sensitivity `ϑ(T) = λ_fT^min + (λ_fT^max - λ_fT^min) exp(-p T)`. -/
noncomputable def treeSensitivity (p : Params) (T : ℝ) : ℝ :=
  p.treeFireMin + (p.treeFireMax - p.treeFireMin) * Real.exp (-p.sensitivityDecay * T)

/-- The tree–grass biomass vector field in grass–tree coordinates `(G, T)`:
`dG/dt = g_G G (1 - G/K_G) - δ_G G - η_TG T G - λ_fG f G` and
`dT/dt = g_T T (1 - T/K_T) - δ_T T - f ϑ(T) ω(G) T`. -/
noncomputable def field (p : Params) (z : State) : State :=
  ![growth p 0 * z 0 * (1 - z 0 / p.capacity 0) - p.mortality 0 * z 0 -
      p.interaction * z 1 * z 0 - p.grassFireLoss * p.fireFrequency * z 0,
    growth p 1 * z 1 * (1 - z 1 / p.capacity 1) - p.mortality 1 * z 1 -
      p.fireFrequency * treeSensitivity p (z 1) * fireIntensity p (z 0) * z 1]

/-- The nonnegative biomass state space. -/
def stateSpace : Set State := {z | ∀ i, 0 ≤ z i}

/-- Tree rainfall threshold `R¹_W = g_T / δ_T`. -/
noncomputable def R1 (p : Params) : ℝ := growth p 1 / p.mortality 1

/-- Grass rainfall/fire threshold `R²_W = g_G / (δ_G + λ_fG f)`. -/
noncomputable def R2 (p : Params) : ℝ :=
  growth p 0 / (p.mortality 0 + p.grassFireLoss * p.fireFrequency)

/-- Forest tree biomass `T* = K_T (1 - 1 / R¹_W)`. -/
noncomputable def Tstar (p : Params) : ℝ := p.capacity 1 * (1 - 1 / R1 p)

/-- Grassland grass biomass `G* = K_G (1 - 1 / R²_W)`. -/
noncomputable def Gstar (p : Params) : ℝ := p.capacity 0 * (1 - 1 / R2 p)

/-- Desert equilibrium `E₀ = (0, 0)`. -/
def desert : State := 0

/-- Forest candidate `E_F = (0, T*)`; existence as a forest requires positive tree biomass. -/
noncomputable def forest (p : Params) : State := ![0, Tstar p]

/-- Grassland candidate `E_G = (G*, 0)`; existence as grassland requires positive grass biomass. -/
noncomputable def grassland (p : Params) : State := ![Gstar p, 0]

/-- Tree invasion threshold at grassland `R_G = g_T / (δ_T + λ_fT^max f ω(G*))`. -/
noncomputable def RG (p : Params) : ℝ :=
  growth p 1 / (p.mortality 1 + p.treeFireMax * p.fireFrequency * fireIntensity p (Gstar p))

/-- Grass invasion threshold at forest under competition or neutrality,
`R_F = g_G / (η_TG T* + δ_G + λ_fG f)`. -/
noncomputable def RF (p : Params) : ℝ :=
  growth p 0 / (p.interaction * Tstar p + p.mortality 0 + p.grassFireLoss * p.fireFrequency)

/-- Grass invasion threshold at forest under facilitation,
`Q_F = (g_G - η_TG T*) / (δ_G + λ_fG f)`. -/
noncomputable def QF (p : Params) : ℝ :=
  (growth p 0 - p.interaction * Tstar p) /
    (p.mortality 0 + p.grassFireLoss * p.fireFrequency)

/-- Local asymptotic stability relative to nonnegative initial biomass: nearby states have
forward solutions remaining physical, every finite solution segment starting sufficiently close
stays close, and every nearby forward solution converges to the equilibrium. -/
def IsLocallyAsymptoticallyStable (p : Params) (e : State) : Prop :=
  e ∈ stateSpace ∧ field p e = 0 ∧
    (∃ r > 0, ∀ z₀ ∈ stateSpace, ‖z₀ - e‖ < r →
      ∃ z : ℝ → State, z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → z t ∈ stateSpace) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ T : ℝ, 0 ≤ T → ∀ z : ℝ → State,
      IsIntegralCurveOn z (fun _ => field p) (Set.Icc 0 T) → z 0 ∈ stateSpace →
        ‖z 0 - e‖ < δ → ∀ t ∈ Set.Icc 0 T, ‖z t - e‖ < ε) ∧
    (∃ r > 0, ∀ z : ℝ → State,
      IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) → z 0 ∈ stateSpace →
        ‖z 0 - e‖ < r → Tendsto z atTop (𝓝 e))

/-- Instability relative to nonnegative biomass, witnessed by physically admissible finite
solution segments escaping a fixed ball from arbitrarily close initial states. -/
def IsUnstable (p : Params) (e : State) : Prop :=
  e ∈ stateSpace ∧ field p e = 0 ∧
    ∃ ε > 0, ∀ δ > 0, ∃ z₀ ∈ stateSpace, ‖z₀ - e‖ < δ ∧
      ∃ T > 0, ∃ z : ℝ → State, z 0 = z₀ ∧
        IsIntegralCurveOn z (fun _ => field p) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, z t ∈ stateSpace) ∧ ε ≤ ‖z T - e‖

/-- **Threshold stability of desert, grassland and forest equilibria.** At fixed positive
rainfall, assume positive maximum growth rates, half-saturation constants, carrying capacities,
tree mortality, fire intensity scale and sensitivity decay, nonnegative grass mortality, fire
frequency and fire losses, and ordered tree sensitivity bounds (`Params.IsPhysical`). These sign and
order assumptions reflect the source's physical parameter ranges; in particular, Table 3 of the
arXiv version allows grass mortality to be zero (range 0–0.6). The additional condition
`0 < p.mortality 0 + p.grassFireLoss * p.fireFrequency` excludes an undefined grass rainfall/fire
threshold. It also makes the denominator of `Q_F` positive and, at an existing forest under
competition or neutrality, the denominator of `R_F` positive. Positive tree mortality keeps
`R¹_W` and `R_G` defined. The desert always exists;
forest and grassland exist with positive biomass exactly when their rainfall thresholds exceed
one. The desert is locally asymptotically stable when both thresholds are below one and unstable
when either exceeds one. Existing grassland is stable below `R_G = 1` and unstable above it.
Existing forest uses `R_F` under competition or neutrality and `Q_F` under facilitation, with the
same strict threshold classifications. Equality cases are left unclassified.

Stability and instability are relative to nonnegative biomass. Stability includes forward
solution existence; instability uses finite solution segments. The linearized prerequisites are
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`, its
solution-existence refinement `exists_solution_and_decay_of_contDiffAt`, and
`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`.
The existence of either positive boundary equilibrium destabilizes bare soil; more generally,
no positive-biomass equilibrium can coexist with a locally asymptotically stable desert.
The source does not prove this last statement; its Remark 1 states that the existence of `E_F` or
`E_G` destabilizes the desert and that there is no bistability between vegetation and bare soil.

Source: I. V. Yatat Djeumen, Y. Dumont, A. Doizy and P. Couteron, "On the usefulness of a
minimalistic model to study tree-grass biomass distributions along biogeographic gradients in
the savanna biome", arXiv:2005.05654, Sections 2–3, Appendix A, Theorem 1 and Remark 1,
https://doi.org/10.48550/arXiv.2005.05654. Published as "A minimalistic model of vegetation
physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381,
https://doi.org/10.1016/j.ecolmodel.2020.109381. -/
theorem_wanted threshold_stability (p : Params) (hPhysical : p.IsPhysical) :
    (desert ∈ stateSpace ∧ field p desert = 0) ∧
    ((forest p ∈ stateSpace ∧ 0 < forest p 1 ∧ field p (forest p) = 0) ↔ 1 < R1 p) ∧
    ((grassland p ∈ stateSpace ∧ 0 < grassland p 0 ∧ field p (grassland p) = 0) ↔
      1 < R2 p) ∧
    (R1 p < 1 → R2 p < 1 → IsLocallyAsymptoticallyStable p desert) ∧
    (1 < R1 p ∨ 1 < R2 p → IsUnstable p desert) ∧
    (1 < R2 p →
      (RG p < 1 → IsLocallyAsymptoticallyStable p (grassland p)) ∧
      (1 < RG p → IsUnstable p (grassland p))) ∧
    (1 < R1 p → 0 ≤ p.interaction →
      (RF p < 1 → IsLocallyAsymptoticallyStable p (forest p)) ∧
      (1 < RF p → IsUnstable p (forest p))) ∧
    (1 < R1 p → p.interaction < 0 →
      (QF p < 1 → IsLocallyAsymptoticallyStable p (forest p)) ∧
      (1 < QF p → IsUnstable p (forest p))) ∧
    (0 < Tstar p ∨ 0 < Gstar p → IsUnstable p desert) ∧
    (∀ e ∈ stateSpace, field p e = 0 → e ≠ desert →
      ¬ IsLocallyAsymptoticallyStable p desert)

end WantedExt.Biology.TreeGrassFireThresholdStabilityWanted
