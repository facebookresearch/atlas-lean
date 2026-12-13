/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LinearizedInstability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz

/-!
# Threshold stability of tree–grass fire equilibria

The rainfall-dependent model at fixed rainfall, with stability relative to nonnegative biomass.

## Main results

* `WantedExt.Biology.TreeGrassFireThresholdStabilityWanted.threshold_stability`: for parameters
  satisfying `Params.IsPhysical`, the desert $(0, 0)$ is an equilibrium; the forest $(0, T^*)$
  is an equilibrium in the quadrant with positive tree biomass exactly when $R^1_W > 1$, and the
  grassland $(G^*, 0)$ one with positive grass biomass exactly when $R^2_W > 1$. The desert is
  locally asymptotically stable when $R^1_W < 1$ and $R^2_W < 1$, and unstable when
  $R^1_W > 1$, $R^2_W > 1$, $T^* > 0$ or $G^* > 0$. When $R^2_W > 1$, the grassland is locally
  asymptotically stable when $R_G < 1$ and unstable when $R_G > 1$. When $R^1_W > 1$, the forest
  is locally asymptotically stable when $R_F < 1$ and unstable when $R_F > 1$ if
  $\eta_{TG} \ge 0$, and the same holds with $Q_F$ if $\eta_{TG} < 0$. If the quadrant holds an
  equilibrium other than the desert, the desert is not locally asymptotically stable.
  Stability and instability are relative to nonnegative biomass, as in
  `IsLocallyAsymptoticallyStable` and `IsUnstable`.

## Implementation notes

* The theorem and the definitions it uses keep the full names they had in the wanted module, so
  that their pages stay linked.
* The grass and tree components of the field are $G\,a(G, T)$ and $T\,b(G, T)$ for per-capita
  rates $a$ and $b$, so the field keeps the quadrant
  (`MetaMathlibExt.orthant_invariant_of_boundary_nonneg`). At the desert, the grassland and the
  forest the Jacobian is upper triangular, since fire intensity and its derivative vanish at zero
  grass.
* Stability: with a Hurwitz Jacobian,
  `MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt` gives
  forward solutions near the equilibrium and their exponential decay, and uniqueness of solutions
  (`ODE_solution_unique_of_mem_Icc_right`) carries the decay to solution segments.
* Instability: at a boundary equilibrium where the per-capita rate of the absent species is
  positive, a solution started slightly inside the quadrant along that species stays in the
  quadrant and grows exponentially in that coordinate until it leaves a fixed ball
  (`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul`).
* The last clause: an equilibrium in the quadrant with $T > 0$ forces $R^1_W > 1$, and one with
  $T = 0$ and $G > 0$ forces $R^2_W > 1$, so the desert is unstable.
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

open Set

/-! ### Per-capita rates, smoothness and the quadrant -/

/-- The per-capita grass rate $g_G (1 - G/K_G) - \delta_G - \eta_{TG} T - \lambda_{fG} f$; the grass
component of `field` is $G$ times it. -/
private noncomputable def grassRate (p : Params) (z : State) : ℝ :=
  growth p 0 * (1 - z 0 / p.capacity 0) - p.mortality 0 - p.interaction * z 1 -
    p.grassFireLoss * p.fireFrequency

/-- The per-capita tree rate $g_T (1 - T/K_T) - \delta_T - f \vartheta(T) \omega(G)$; the tree
component of `field` is $T$ times it. -/
private noncomputable def treeRate (p : Params) (z : State) : ℝ :=
  growth p 1 * (1 - z 1 / p.capacity 1) - p.mortality 1 -
    p.fireFrequency * treeSensitivity p (z 1) * fireIntensity p (z 0)

/-- The field in terms of the per-capita rates. -/
private theorem field_eq (p : Params) (z : State) :
    field p z = ![z 0 * grassRate p z, z 1 * treeRate p z] := by
  ext i; fin_cases i <;> simp [field, grassRate, treeRate] <;> ring

/-- The grass component of the field. -/
private theorem field_apply_zero (p : Params) (z : State) : field p z 0 = z 0 * grassRate p z := by
  rw [field_eq]; simp

/-- The tree component of the field. -/
private theorem field_apply_one (p : Params) (z : State) : field p z 1 = z 1 * treeRate p z := by
  rw [field_eq]; simp

/-- Fire intensity vanishes at zero grass. -/
private theorem fireIntensity_zero (p : Params) : fireIntensity p 0 = 0 := by simp [fireIntensity]

/-- Fire intensity is nonnegative. -/
private theorem fireIntensity_nonneg (p : Params) (G : ℝ) : 0 ≤ fireIntensity p G := by
  unfold fireIntensity; positivity

/-- Tree fire sensitivity is at least $\lambda_{fT}^{min}$ when
$\lambda_{fT}^{min} \le \lambda_{fT}^{max}$. -/
private theorem le_treeSensitivity (p : Params) (h : p.treeFireMin ≤ p.treeFireMax) (T : ℝ) :
    p.treeFireMin ≤ treeSensitivity p T := by
  unfold treeSensitivity
  have := mul_nonneg (sub_nonneg.2 h) (Real.exp_pos (-p.sensitivityDecay * T)).le
  linarith

/-- Tree fire sensitivity at zero tree biomass is its maximum. -/
private theorem treeSensitivity_zero (p : Params) : treeSensitivity p 0 = p.treeFireMax := by
  simp [treeSensitivity]

/-- The per-capita grass rate is $C^1$. -/
private theorem contDiff_grassRate (p : Params) : ContDiff ℝ 1 (grassRate p) := by
  have h0 : ContDiff ℝ 1 (fun z : State => z 0) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  have h1 : ContDiff ℝ 1 (fun z : State => z 1) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  unfold grassRate
  exact (((contDiff_const.mul (contDiff_const.sub (h0.div_const _))).sub contDiff_const).sub
    (contDiff_const.mul h1)).sub contDiff_const

/-- The per-capita tree rate is $C^1$ for $\alpha > 0$. -/
private theorem contDiff_treeRate (p : Params) (hα : 0 < p.fireScale) :
    ContDiff ℝ 1 (treeRate p) := by
  have h0 : ContDiff ℝ 1 (fun z : State => z 0) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  have h1 : ContDiff ℝ 1 (fun z : State => z 1) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  have hω : ContDiff ℝ 1 (fun z : State => fireIntensity p (z 0)) := by
    unfold fireIntensity
    exact (h0.pow 2).div ((h0.pow 2).add contDiff_const) fun z => by positivity
  have hϑ : ContDiff ℝ 1 (fun z : State => treeSensitivity p (z 1)) := by
    unfold treeSensitivity
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul h1)))
  unfold treeRate
  exact ((contDiff_const.mul (contDiff_const.sub (h1.div_const _))).sub contDiff_const).sub
    ((contDiff_const.mul hϑ).mul hω)

/-- The field is $C^1$ for $\alpha > 0$. -/
private theorem contDiff_field (p : Params) (hα : 0 < p.fireScale) : ContDiff ℝ 1 (field p) := by
  rw [show field p = fun z => ![z 0 * grassRate p z, z 1 * treeRate p z] from
    funext (field_eq p)]
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).mul (contDiff_grassRate p)
  · simpa using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).mul (contDiff_treeRate p hα)

/-- On the boundary of the quadrant the field points into it. -/
private theorem boundary_nonneg (p : Params) (y : State) (_hy : ∀ s, 0 ≤ y s) (j : Fin 2)
    (hj : y j = 0) : 0 ≤ field p y j := by
  fin_cases j
  · simp only [Fin.zero_eta] at hj ⊢; rw [field_apply_zero, hj, zero_mul]
  · simp only [Fin.mk_one] at hj ⊢; rw [field_apply_one, hj, zero_mul]

/-! ### Jacobians -/

/-- A linear functional on $\mathbb{R}^2$ in coordinates. -/
private theorem clm_apply_eq (L : State →L[ℝ] ℝ) (v : State) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) := by
  have hv : v = v 0 • (Pi.single 0 1 : State) + v 1 • (Pi.single 1 1 : State) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul, smul_eq_mul]

/-- The Jacobian of the field from the derivatives of the per-capita rates. -/
private theorem hasFDerivAt_field (p : Params) {z : State} {Da Db : State →L[ℝ] ℝ}
    (ha : HasFDerivAt (grassRate p) Da z) (hb : HasFDerivAt (treeRate p) Db z) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![z 0 * Da (Pi.single 0 1) + grassRate p z, z 0 * Da (Pi.single 1 1);
        z 1 * Db (Pi.single 0 1), z 1 * Db (Pi.single 1 1) + treeRate p z])) z := by
  rw [show field p = fun z => ![z 0 * grassRate p z, z 1 * treeRate p z] from
    funext (field_eq p)]
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (0 : Fin 2) z).fun_mul
      ha).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, clm_apply_eq Da v]
    ring
  · refine ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (1 : Fin 2) z).fun_mul
      hb).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, clm_apply_eq Db v]
    ring

/-- The per-capita grass rate is affine. -/
private theorem hasFDerivAt_grassRate (p : Params) (z : State) :
    HasFDerivAt (grassRate p)
      ((-(growth p 0 / p.capacity 0)) • (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ) +
      (-p.interaction) • (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ)) z := by
  have h0 : HasFDerivAt (fun z : State => z 0) (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (0 : Fin 2) z
  have h1 : HasFDerivAt (fun z : State => z 1) (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (1 : Fin 2) z
  have hfun : grassRate p = fun z => growth p 0 * (1 - z 0 * (p.capacity 0)⁻¹) - p.mortality 0 -
      p.interaction * z 1 - p.grassFireLoss * p.fireFrequency := by
    funext z; simp [grassRate, div_eq_mul_inv]
  rw [hfun]
  refine (((((h0.mul_const (p.capacity 0)⁻¹).const_sub 1).const_mul (growth p 0)).sub_const
    (p.mortality 0)).sub (h1.const_mul p.interaction)).sub_const _ |>.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Fire intensity has zero derivative at zero grass. -/
private theorem hasDerivAt_fireIntensity_zero (p : Params) (hα : 0 < p.fireScale) :
    HasDerivAt (fireIntensity p) 0 0 := by
  have h := (hasDerivAt_pow 2 (0 : ℝ)).fun_div
    ((hasDerivAt_pow 2 (0 : ℝ)).add_const (p.fireScale ^ 2)) (by positivity)
  have hf : fireIntensity p = fun x => x ^ 2 / (x ^ 2 + p.fireScale ^ 2) := rfl
  rw [hf]
  convert h using 1
  simp

/-- The derivative of tree fire sensitivity. -/
private theorem hasDerivAt_treeSensitivity (p : Params) (T : ℝ) :
    HasDerivAt (treeSensitivity p) ((p.treeFireMax - p.treeFireMin) *
      (Real.exp (-p.sensitivityDecay * T) * (-p.sensitivityDecay))) T := by
  have h0 : HasDerivAt (fun x : ℝ => -p.sensitivityDecay * x) (-p.sensitivityDecay) T := by
    simpa using (hasDerivAt_id T).const_mul (-p.sensitivityDecay)
  exact (h0.exp.const_mul (p.treeFireMax - p.treeFireMin)).const_add p.treeFireMin

/-- The derivative of tree fire sensitivity of the tree coordinate. -/
private theorem hasFDerivAt_treeSensitivity_comp (p : Params) (z : State) :
    HasFDerivAt (fun z : State => treeSensitivity p (z 1))
      (((p.treeFireMax - p.treeFireMin) *
        (Real.exp (-p.sensitivityDecay * z 1) * (-p.sensitivityDecay))) •
        (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ)) z :=
  HasDerivAt.comp_hasFDerivAt (h₂ := treeSensitivity p) (f := fun z : State => z 1) z
    (hasDerivAt_treeSensitivity p (z 1))
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (1 : Fin 2) z)

/-- At zero grass the per-capita tree rate has derivative $-(g_T / K_T)$ in the tree direction
only, for $\alpha > 0$. -/
private theorem hasFDerivAt_treeRate_of_zero (p : Params) (hα : 0 < p.fireScale) {z : State}
    (hz : z 0 = 0) :
    HasFDerivAt (treeRate p) ((0 : ℝ) • (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ) +
      (-(growth p 1 / p.capacity 1)) • (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ)) z := by
  have h0 : HasFDerivAt (fun z : State => z 0) (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (0 : Fin 2) z
  have h1 : HasFDerivAt (fun z : State => z 1) (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (1 : Fin 2) z
  have hω : HasFDerivAt (fun z : State => fireIntensity p (z 0))
      ((0 : ℝ) • (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ)) z := by
    have h : HasDerivAt (fireIntensity p) 0 (z 0) := by
      rw [hz]; exact hasDerivAt_fireIntensity_zero p hα
    exact h.comp_hasFDerivAt z h0
  have hϑ := hasFDerivAt_treeSensitivity_comp p z
  have hfun : treeRate p = fun z => (growth p 1 * (1 - z 1 * (p.capacity 1)⁻¹) - p.mortality 1) -
      p.fireFrequency * treeSensitivity p (z 1) * fireIntensity p (z 0) := by
    funext z; simp [treeRate, div_eq_mul_inv]
  rw [hfun]
  refine (((((h1.mul_const (p.capacity 1)⁻¹).const_sub 1).const_mul (growth p 1)).sub_const
    (p.mortality 1)).sub ((hϑ.const_mul p.fireFrequency).fun_mul hω)).congr_fderiv ?_
  ext v
  simp [hz, fireIntensity_zero, smul_eq_mul]
  ring

/-- A real $2 \times 2$ matrix with zero lower-left entry and negative diagonal is Hurwitz. -/
private theorem isHurwitz_two {J : Matrix (Fin 2) (Fin 2) ℝ} (h10 : J 1 0 = 0) (h00 : J 0 0 < 0)
    (h11 : J 1 1 < 0) : J.IsHurwitz := by
  have hJ : J.IsUpperTriangular := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
  refine hJ.isHurwitz_iff.2 fun i => ?_
  fin_cases i
  · exact h00
  · exact h11

/-! ### Stability and instability relative to the quadrant -/

/-- **Instability relative to the quadrant across a boundary face.** Let $F$ be a $C^1$ field on
$\mathbb{R}^2$ that keeps the closed quadrant (its $j$-th component is nonnegative where $y \ge 0$
and $y_j = 0$), let $e$ be a point of the quadrant with $e_i = 0$, and let
$F_i(z) = z_i\, c(z)$ with $c$ continuous and $c(e) > 0$. Then for some $\varepsilon > 0$, every
neighbourhood of $e$ holds a quadrant point from which a solution segment on some $[0, T]$,
$T > 0$, stays in the quadrant and ends at distance at least $\varepsilon$ from $e$. -/
private theorem unstable_of_coord {F : State → State} (hF : ContDiff ℝ 1 F)
    (hbd : ∀ y : State, (∀ s, 0 ≤ y s) → ∀ j, y j = 0 → 0 ≤ F y j)
    {e : State} (he : ∀ s, 0 ≤ e s) (i : Fin 2) (hei : e i = 0)
    {c : State → ℝ} (hc : Continuous c) (hFi : ∀ z, F z i = z i * c z) (hce : 0 < c e) :
    ∃ ε > 0, ∀ δ > 0, ∃ z₀ : State, (∀ s, 0 ≤ z₀ s) ∧ ‖z₀ - e‖ < δ ∧
      ∃ T > 0, ∃ z : ℝ → State, z 0 = z₀ ∧
        IsIntegralCurveOn z (fun _ => F) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∀ s, 0 ≤ z t s) ∧ ε ≤ ‖z T - e‖ := by
  obtain ⟨ρ, hρ, K, g, hgLip, hgEq⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_lipschitzWith_eqOn_closedBall
      (hF.contDiffAt (x := e))
  -- `c ≥ c e / 2` near `e`
  obtain ⟨ε₁, hε₁, hcball⟩ : ∃ ε₁ > 0, ∀ z ∈ Metric.closedBall e ε₁, c e / 2 ≤ c z := by
    have := (hc.tendsto e).eventually (Ioi_mem_nhds (show c e / 2 < c e by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨r / 2, by positivity, fun z hz => le_of_lt (hball (Metric.closedBall_subset_ball
      (by linarith) hz))⟩
  set ε := min ρ ε₁ with hε
  have hεpos : 0 < ε := lt_min hρ hε₁
  refine ⟨ε, hεpos, fun δ hδ => ?_⟩
  set τ := min δ ε / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hτδ : τ < δ := by have := min_le_left δ ε; linarith
  have hτε : τ < ε := by have := min_le_right δ ε; linarith
  set z₀ : State := Function.update e i τ with hz₀
  have hdiff : ∀ s, (z₀ - e) s = if s = i then τ else 0 := fun s => by
    by_cases hs : s = i
    · subst hs; simp [z₀, hei]
    · simp [z₀, hs]
  have hz₀e : ‖z₀ - e‖ = τ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hτpos.le).2 fun s => ?_) ?_
    · rw [hdiff s]; split_ifs <;> simp [abs_of_pos hτpos, hτpos.le]
    · have := norm_le_pi_norm (z₀ - e) i
      simpa [hdiff i, Real.norm_eq_abs, abs_of_pos hτpos] using this
  have hz₀nn : ∀ s, 0 ≤ z₀ s := fun s => by
    by_cases hs : s = i
    · subst hs; simp [z₀, hτpos.le]
    · simp [z₀, hs, he s]
  -- the global solution of the Lipschitz extension
  obtain ⟨x, ⟨hx0, hx⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 z₀ K (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  -- it leaves the open ball of radius `ε`
  have hexit : ∃ t₁, 0 ≤ t₁ ∧ ε ≤ ‖x t₁ - e‖ := by
    by_contra hnot
    push Not at hnot
    have hball : ∀ t, 0 ≤ t → x t ∈ Metric.closedBall e ε := fun t ht =>
      Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (hnot t ht).le)
    have hxF : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t := fun t ht => by
      have := hx t
      rwa [← hgEq (Metric.closedBall_subset_closedBall (min_le_left _ _) (hball t ht))] at this
    set d : ℝ → ℝ := fun t => x t i
    have hd : ∀ t, 0 ≤ t → HasDerivAt d (c (x t) * d t) t := fun t ht => by
      have h' : HasDerivAt (fun s => x s i) (F (x t) i) t := hasDerivAt_pi.1 (hxF t ht) i
      simpa [d, hFi, mul_comm] using h'
    have hdpos : ∀ t, 0 ≤ t → 0 < d t := fun t ht =>
      MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul hd
        (fun s _ _ => (hc.comp hxc).continuousAt.continuousWithinAt)
        (by simp [d, hx0, z₀, hτpos]) ht
    set κ := c e / 2
    have hκ : 0 < κ := by positivity
    -- `d t * exp (-κ t)` is nondecreasing
    have hE : ∀ t, HasDerivAt (fun t => Real.exp (-(κ * t))) (Real.exp (-(κ * t)) * (-κ)) t :=
      fun t => by
        have h0 : HasDerivAt (fun t : ℝ => -(κ * t)) (-κ) t := by
          have := ((hasDerivAt_id t).const_mul κ).fun_neg
          simpa using this
        exact h0.exp
    have hmono : MonotoneOn (fun t => d t * Real.exp (-(κ * t))) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => ((hd t ht).continuousAt.mul (hE t).continuousAt).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        exact ((hd t (le_of_lt ht)).mul (hE t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have h1 : HasDerivAt (fun t => d t * Real.exp (-(κ * t))) _ t :=
          (hd t (le_of_lt ht)).mul (hE t)
        rw [h1.deriv]
        have hcz : κ ≤ c (x t) := hcball _ (Metric.closedBall_subset_closedBall
          (min_le_right _ _) (hball t (le_of_lt ht)))
        have hdp := hdpos t (le_of_lt ht)
        have hexp := Real.exp_pos (-(κ * t))
        nlinarith [mul_pos hdp hexp]
    -- so `d` grows at least like `τ exp (κ t)`
    obtain ⟨t, ht, hlarge⟩ : ∃ t, 0 ≤ t ∧ ε < τ * Real.exp (κ * t) := by
      refine ⟨Real.log (ε / τ + 1) / κ,
        div_nonneg (Real.log_nonneg (by have := div_pos hεpos hτpos; linarith)) hκ.le, ?_⟩
      rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log (by positivity)]
      field_simp
      nlinarith
    have hdt : τ * Real.exp (κ * t) ≤ d t := by
      have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
      have hd0 : d 0 = τ := by simp [d, hx0, z₀]
      rw [hd0] at this
      have he' : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc τ * Real.exp (κ * t) ≤ d t * Real.exp (-(κ * t)) * Real.exp (κ * t) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = d t := by rw [mul_assoc, he', mul_one]
    have hnorm : |d t| ≤ ‖x t - e‖ := by
      have := norm_le_pi_norm (x t - e) i
      simpa [d, hei, Real.norm_eq_abs] using this
    have := hnot t ht
    have : d t < ε := lt_of_le_of_lt (le_abs_self _) (hnorm.trans_lt this)
    linarith
  obtain ⟨t₁, ht₁, hεt₁⟩ := hexit
  -- the first exit time
  set S : Set ℝ := Icc 0 t₁ ∩ {t | ε ≤ ‖x t - e‖} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const
    (continuous_norm.comp (hxc.sub continuous_const)))
  have hSne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hεt₁⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf S with hT
  have hTS : T ∈ S := hSc.csInf_mem hSne hSbdd
  have hTnn : 0 ≤ T := hTS.1.1
  have hbefore : ∀ t, 0 ≤ t → t < T → ‖x t - e‖ < ε := fun t ht htT => by
    by_contra hge
    push Not at hge
    have : T ≤ t := csInf_le hSbdd ⟨⟨ht, htT.le.trans hTS.1.2⟩, hge⟩
    linarith
  have hTpos : 0 < T := by
    rcases hTnn.lt_or_eq with h | h
    · exact h
    · have h2 : ε ≤ ‖x T - e‖ := hTS.2
      rw [← h, hx0, hz₀e] at h2
      linarith
  -- on `[0, T]` the solution stays in the closed ball of radius `ε`
  have hle : ∀ t ∈ Icc 0 T, ‖x t - e‖ ≤ ε := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (hbefore t ht.1 h).le
    · -- at `T`, by continuity from the left
      rw [h]
      have hcl : ContinuousWithinAt (fun s => ‖x s - e‖) (Ico 0 T) T :=
        (continuous_norm.comp (hxc.sub continuous_const)).continuousWithinAt
      have hmem : T ∈ closure (Ico 0 T) := by
        rw [closure_Ico hTpos.ne]; exact ⟨hTnn, le_rfl⟩
      exact ContinuousWithinAt.closure_le hmem hcl continuousWithinAt_const
        (fun s hs => (hbefore s hs.1 hs.2).le)
  have hxF : ∀ t ∈ Icc 0 T, HasDerivAt x (F (x t)) t := fun t ht => by
    have hb : x t ∈ Metric.closedBall e ρ := Metric.mem_closedBall.2
      (by rw [dist_eq_norm]; exact (hle t ht).trans (min_le_left _ _))
    have := hx t
    rwa [← hgEq hb] at this
  refine ⟨z₀, hz₀nn, hz₀e ▸ hτδ, T, hTpos, x, hx0, fun t ht => (hxF t ht).hasDerivWithinAt,
    fun t ht => ?_, hTS.2⟩
  exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF.locallyLipschitz hbd
    (convex_Icc 0 T) hxF ⟨le_rfl, hTnn⟩ (by rw [hx0]; exact hz₀nn) t ht ht.1

/-- For a $C^1$ field, a solution segment on $[0, T]$ agrees there with a forward solution that
has the same initial state. -/
private theorem eqOn_of_segment {F : State → State} (hF : ContDiff ℝ 1 F) {T : ℝ} {z x : ℝ → State}
    (hz : IsIntegralCurveOn z (fun _ => F) (Icc 0 T))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) (h0 : z 0 = x 0) : EqOn z x (Icc 0 T) := by
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  set R := max R₁ R₂
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : State) R) hF.locallyLipschitz.locallyLipschitzOn
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => Metric.closedBall (0 : State) R) (fun _ _ => hK) hzc (fun t ht => ?_)
    (fun t ht => ?_) hxc (fun t ht => (hx t ht.1).hasDerivWithinAt) (fun t ht => ?_) h0
  · exact (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsGE ht.2) (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_left ht.1)))
  · exact mem_closedBall_zero_iff.2 ((hR₁ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact mem_closedBall_zero_iff.2 ((hR₂ t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))

/-- **Stability relative to the quadrant from a Hurwitz Jacobian.** Let $F$ be a $C^1$ field on
$\mathbb{R}^2$ that keeps the closed quadrant, with $F(e) = 0$ and a Hurwitz Jacobian $J$ at $e$.
Then quadrant points near $e$ start forward solutions that stay in the quadrant, solution
segments starting near $e$ stay near $e$, and forward solutions starting near $e$ converge to
$e$. -/
private theorem las_of_hurwitz {F : State → State} (hF : ContDiff ℝ 1 F)
    (hbd : ∀ y : State, (∀ s, 0 ≤ y s) → ∀ j, y j = 0 → 0 ≤ F y j)
    {e : State} (hFe : F e = 0) {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) e)
    (hH : J.IsHurwitz) :
    (∃ r > 0, ∀ z₀ : State, (∀ s, 0 ≤ z₀ s) → ‖z₀ - e‖ < r →
      ∃ z : ℝ → State, z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => F) (Ici 0) ∧
        ∀ t, 0 ≤ t → ∀ s, 0 ≤ z t s) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ T : ℝ, 0 ≤ T → ∀ z : ℝ → State,
      IsIntegralCurveOn z (fun _ => F) (Icc 0 T) → (∀ s, 0 ≤ z 0 s) →
        ‖z 0 - e‖ < δ → ∀ t ∈ Icc 0 T, ‖z t - e‖ < ε) ∧
    (∃ r > 0, ∀ z : ℝ → State, IsIntegralCurveOn z (fun _ => F) (Ici 0) →
      (∀ s, 0 ≤ z 0 s) → ‖z 0 - e‖ < r → Tendsto z atTop (𝓝 e)) := by
  obtain ⟨δ₀, C, α, hδ₀, hC, hα, hsol⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt hFe hJ hH
      hF.contDiffAt
  refine ⟨⟨δ₀, hδ₀, fun z₀ hz₀ hd => ?_⟩, fun ε hε => ?_, ⟨δ₀, hδ₀, fun z hz hz0 hd => ?_⟩⟩
  · obtain ⟨x, hx0, hx⟩ := (hsol z₀ hd).1
    refine ⟨x, hx0, fun t ht => (hx t ht).hasDerivWithinAt, fun t ht s => ?_⟩
    exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF.locallyLipschitz hbd
      (convex_Ici 0) (fun t ht => hx t ht) (mem_Ici.2 le_rfl) (by rw [hx0]; exact hz₀) t ht ht s
  · refine ⟨min δ₀ (ε / (C + 1)), by positivity, fun T hT z hz hz0 hd t ht => ?_⟩
    have hd₀ : ‖z 0 - e‖ < δ₀ := hd.trans_le (min_le_left _ _)
    obtain ⟨x, hx0, hx⟩ := (hsol (z 0) hd₀).1
    have heq := eqOn_of_segment hF hz hx hx0.symm ht
    rw [heq]
    have hdec := (hsol (z 0) hd₀).2 x hx hx0 t ht.1
    have hexp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have hlt : ‖z 0 - e‖ < ε / (C + 1) := hd.trans_le (min_le_right _ _)
    calc ‖x t - e‖ ≤ C * Real.exp (-(α * t)) * ‖z 0 - e‖ := hdec
      _ ≤ C * 1 * (ε / (C + 1)) := by gcongr
      _ < ε := by
        rw [mul_one, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  · obtain ⟨x, hx0, hx⟩ := (hsol (z 0) hd).1
    have heq : ∀ t, 0 ≤ t → z t = x t := fun t ht =>
      eqOn_of_segment hF (hz.mono Icc_subset_Ici_self) hx hx0.symm ⟨ht, le_rfl⟩
    have hdec := (hsol (z 0) hd).2 x hx hx0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => (heq t ht) ▸ hdec t ht) ?_
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * ‖z 0 - e‖) atTop
        (𝓝 (C * 0 * ‖z 0 - e‖)) := (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
    simpa using this


/-- Instability excludes local asymptotic stability. -/
private theorem not_isLocallyAsymptoticallyStable_of_isUnstable {p : Params} {e : State}
    (h : IsUnstable p e) : ¬ IsLocallyAsymptoticallyStable p e := by
  rintro ⟨-, -, -, hstab, -⟩
  obtain ⟨-, -, ε, hε, hesc⟩ := h
  obtain ⟨δ, hδ, hδε⟩ := hstab ε hε
  obtain ⟨z₀, hz₀, hz₀δ, T, hT, z, hz0, hz, -, hzε⟩ := hesc δ hδ
  have := hδε T hT.le z hz (hz0 ▸ hz₀) (hz0 ▸ hz₀δ) T ⟨hT.le, le_rfl⟩
  linarith

/-- Local asymptotic stability at an equilibrium in the quadrant with a Hurwitz Jacobian. -/
private theorem isLocallyAsymptoticallyStable_of_isHurwitz {p : Params} (hα : 0 < p.fireScale)
    {e : State} (he : e ∈ stateSpace) (hFe : field p e = 0) {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) e)
    (hH : J.IsHurwitz) : IsLocallyAsymptoticallyStable p e := by
  obtain ⟨h1, h2, h3⟩ := las_of_hurwitz (contDiff_field p hα) (boundary_nonneg p) hFe hJ hH
  exact ⟨he, hFe, h1, h2, h3⟩

/-- Instability at an equilibrium in the quadrant across the face $z_i = 0$, where the field's
$i$-th component is $z_i\, c(z)$ with $c$ continuous and $c(e) > 0$. -/
private theorem isUnstable_of_rate {p : Params} (hα : 0 < p.fireScale) {e : State}
    (he : e ∈ stateSpace) (hFe : field p e = 0) (i : Fin 2) (hei : e i = 0) {c : State → ℝ}
    (hc : Continuous c) (hFi : ∀ z, field p z i = z i * c z) (hce : 0 < c e) :
    IsUnstable p e := by
  obtain ⟨ε, hε, h⟩ := unstable_of_coord (contDiff_field p hα) (boundary_nonneg p) he i hei hc
    hFi hce
  refine ⟨he, hFe, ε, hε, fun δ hδ => ?_⟩
  obtain ⟨z₀, hz₀, hz₀δ, T, hT, z, hz0, hz, hzq, hzε⟩ := h δ hδ
  exact ⟨z₀, hz₀, hz₀δ, T, hT, z, hz0, hz, hzq, hzε⟩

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
theorem threshold_stability (p : Params) (hPhysical : p.IsPhysical) :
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
      ¬ IsLocallyAsymptoticallyStable p desert) := by
  obtain ⟨hW, hγ, hb, hK, -, hδT, hm, hlam, hmin, hminmax, hα, -, hf⟩ := hPhysical
  have hgG : 0 < growth p 0 := div_pos (mul_pos (hγ 0) hW) (add_pos (hb 0) hW)
  have hgT : 0 < growth p 1 := div_pos (mul_pos (hγ 1) hW) (add_pos (hb 1) hW)
  have hR1pos : 0 < R1 p := div_pos hgT hδT
  have hR2pos : 0 < R2 p := div_pos hgG hm
  have hR1 : 1 < R1 p ↔ p.mortality 1 < growth p 1 := one_lt_div hδT
  have hR2 : 1 < R2 p ↔ p.mortality 0 + p.grassFireLoss * p.fireFrequency < growth p 0 :=
    one_lt_div hm
  have hTstar : 0 < Tstar p ↔ 1 < R1 p := by
    unfold Tstar
    rw [mul_pos_iff_of_pos_left (hK 1), sub_pos, div_lt_one hR1pos]
  have hGstar : 0 < Gstar p ↔ 1 < R2 p := by
    unfold Gstar
    rw [mul_pos_iff_of_pos_left (hK 0), sub_pos, div_lt_one hR2pos]
  have hfor0 : forest p 0 = 0 := by simp [forest]
  have hfor1 : forest p 1 = Tstar p := by simp [forest]
  have hgr0 : grassland p 0 = Gstar p := by simp [grassland]
  have hgr1 : grassland p 1 = 0 := by simp [grassland]
  -- the rates at the equilibria
  have hdesA : grassRate p desert =
      growth p 0 - (p.mortality 0 + p.grassFireLoss * p.fireFrequency) := by
    simp [grassRate, desert]; ring
  have hdesB : treeRate p desert = growth p 1 - p.mortality 1 := by
    simp [treeRate, desert, fireIntensity_zero]
  have hdesA0 : grassRate p 0 = growth p 0 - (p.mortality 0 + p.grassFireLoss * p.fireFrequency) :=
    hdesA
  have hdesB0 : treeRate p 0 = growth p 1 - p.mortality 1 := hdesB
  have hforB : treeRate p (forest p) = 0 := by
    have hT : Tstar p * (1 / p.capacity 1) = 1 - 1 / R1 p := by
      unfold Tstar; field_simp [(hK 1).ne']
    simp only [treeRate, hfor0, hfor1, fireIntensity_zero, mul_zero, sub_zero]
    unfold R1 at hT
    rw [div_eq_mul_one_div (Tstar p), hT]
    field_simp [hgT.ne', hδT.ne']
    ring
  have hforA : grassRate p (forest p) = growth p 0 - (p.interaction * Tstar p + p.mortality 0 +
      p.grassFireLoss * p.fireFrequency) := by
    simp [grassRate, hfor0, hfor1]; ring
  have hgrA : grassRate p (grassland p) = 0 := by
    have hG : Gstar p * (1 / p.capacity 0) = 1 - 1 / R2 p := by
      unfold Gstar; field_simp [(hK 0).ne']
    simp only [grassRate, hgr0, hgr1, mul_zero, sub_zero]
    unfold R2 at hG
    rw [div_eq_mul_one_div (Gstar p), hG]
    field_simp [hgG.ne', hm.ne']
    ring
  have hgrB : treeRate p (grassland p) = growth p 1 - (p.mortality 1 +
      p.treeFireMax * p.fireFrequency * fireIntensity p (Gstar p)) := by
    simp [treeRate, hgr0, hgr1, treeSensitivity_zero]; ring
  -- the equilibria
  have hdesE : desert ∈ stateSpace ∧ field p desert = 0 :=
    ⟨fun i => by simp [desert], by ext i; fin_cases i <;> simp [field, desert]⟩
  have hforE : 1 < R1 p → forest p ∈ stateSpace ∧ field p (forest p) = 0 := fun h =>
    ⟨fun i => by fin_cases i <;> simp [forest, (hTstar.2 h).le], by
      ext i; fin_cases i
      · simp [field_apply_zero, hfor0]
      · simp [field_apply_one, hforB]⟩
  have hgrE : 1 < R2 p → grassland p ∈ stateSpace ∧ field p (grassland p) = 0 := fun h =>
    ⟨fun i => by fin_cases i <;> simp [grassland, (hGstar.2 h).le], by
      ext i; fin_cases i
      · simp [field_apply_zero, hgrA]
      · simp [field_apply_one, hgr1]⟩
  -- the Jacobians
  have hJdes := hasFDerivAt_field p (hasFDerivAt_grassRate p desert)
    (hasFDerivAt_treeRate_of_zero p hα (z := desert) (by simp [desert]))
  have hJfor := hasFDerivAt_field p (hasFDerivAt_grassRate p (forest p))
    (hasFDerivAt_treeRate_of_zero p hα hfor0)
  have hJgr := hasFDerivAt_field p (hasFDerivAt_grassRate p (grassland p))
    (((contDiff_treeRate p hα).differentiable one_ne_zero (grassland p)).hasFDerivAt)
  have hcA : Continuous (grassRate p) := (contDiff_grassRate p).continuous
  have hcB : Continuous (treeRate p) := (contDiff_treeRate p hα).continuous
  -- the desert
  have hdesU : 1 < R1 p ∨ 1 < R2 p → IsUnstable p desert := by
    rintro (h | h)
    · exact isUnstable_of_rate hα hdesE.1 hdesE.2 1 (by simp [desert]) hcB (field_apply_one p)
        (by rw [hdesB]; linarith [hR1.1 h])
    · exact isUnstable_of_rate hα hdesE.1 hdesE.2 0 (by simp [desert]) hcA (field_apply_zero p)
        (by rw [hdesA]; linarith [hR2.1 h])
  have hdesL : R1 p < 1 → R2 p < 1 → IsLocallyAsymptoticallyStable p desert := fun h1 h2 => by
    refine isLocallyAsymptoticallyStable_of_isHurwitz hα hdesE.1 hdesE.2 hJdes
      (isHurwitz_two ?_ ?_ ?_)
    · simp [desert]
    · have := (div_lt_one hm).1 h2
      simp [desert, hdesA0]; linarith
    · have := (div_lt_one hδT).1 h1
      simp [desert, hdesB0]; linarith
  -- the forest, by the sign of the grass rate there
  have hforL : 1 < R1 p → grassRate p (forest p) < 0 →
      IsLocallyAsymptoticallyStable p (forest p) := fun h hμ => by
    refine isLocallyAsymptoticallyStable_of_isHurwitz hα (hforE h).1 (hforE h).2 hJfor
      (isHurwitz_two ?_ ?_ ?_)
    · simp
    · simpa [hfor0] using hμ
    · have hT := hTstar.2 h
      simp [hfor1, hforB]
      have : 0 < growth p 1 / p.capacity 1 := div_pos hgT (hK 1)
      nlinarith
  have hforU : 1 < R1 p → 0 < grassRate p (forest p) → IsUnstable p (forest p) := fun h hμ =>
    isUnstable_of_rate hα (hforE h).1 (hforE h).2 0 hfor0 hcA (field_apply_zero p) hμ
  -- the grassland, by the sign of the tree rate there
  have hgrD : 0 < p.mortality 1 + p.treeFireMax * p.fireFrequency * fireIntensity p (Gstar p) := by
    have := mul_nonneg (mul_nonneg (hmin.trans hminmax) hf) (fireIntensity_nonneg p (Gstar p))
    linarith
  refine ⟨hdesE, ⟨fun h => hTstar.1 (hfor1 ▸ h.2.1), fun h => ⟨(hforE h).1, hfor1 ▸ hTstar.2 h,
    (hforE h).2⟩⟩, ⟨fun h => hGstar.1 (hgr0 ▸ h.2.1), fun h => ⟨(hgrE h).1, hgr0 ▸ hGstar.2 h,
    (hgrE h).2⟩⟩, hdesL, hdesU, fun h => ⟨fun hRG => ?_, fun hRG => ?_⟩,
    fun h hη => ⟨fun hRF => hforL h ?_, fun hRF => hforU h ?_⟩,
    fun h _ => ⟨fun hQF => hforL h ?_, fun hQF => hforU h ?_⟩,
    fun h => hdesU (h.imp hTstar.1 hGstar.1), fun e he hFe hne => ?_⟩
  · -- grassland stable
    have hκ := (div_lt_one hgrD).1 hRG
    refine isLocallyAsymptoticallyStable_of_isHurwitz hα (hgrE h).1 (hgrE h).2 hJgr
      (isHurwitz_two ?_ ?_ ?_)
    · simp [hgr1]
    · have hG := hGstar.2 h
      simp [hgr0, hgrA]
      have : 0 < growth p 0 / p.capacity 0 := div_pos hgG (hK 0)
      nlinarith
    · simp [hgr1, hgrB]; linarith
  · -- grassland unstable
    have hκ := (one_lt_div hgrD).1 hRG
    exact isUnstable_of_rate hα (hgrE h).1 (hgrE h).2 1 hgr1 hcB (field_apply_one p)
      (by rw [hgrB]; linarith)
  · have hD : 0 < p.interaction * Tstar p + p.mortality 0 + p.grassFireLoss * p.fireFrequency := by
      have := mul_nonneg hη (hTstar.2 h).le; linarith
    rw [hforA]; linarith [(div_lt_one hD).1 hRF]
  · have hD : 0 < p.interaction * Tstar p + p.mortality 0 + p.grassFireLoss * p.fireFrequency := by
      have := mul_nonneg hη (hTstar.2 h).le; linarith
    rw [hforA]; linarith [(one_lt_div hD).1 hRF]
  · rw [hforA]; linarith [(div_lt_one hm).1 hQF]
  · rw [hforA]; linarith [(one_lt_div hm).1 hQF]
  · -- an equilibrium other than the desert makes the desert unstable
    refine not_isLocallyAsymptoticallyStable_of_isUnstable (hdesU ?_)
    have he0 : 0 ≤ e 0 := he 0
    have he1 : 0 ≤ e 1 := he 1
    rcases he1.lt_or_eq with hT | hT
    · left
      have hb0 : treeRate p e = 0 := by
        have := field_apply_one p e
        rw [hFe, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hT.ne'
      have hϑ := (hmin.trans (le_treeSensitivity p hminmax (e 1)))
      have hfire := mul_nonneg (mul_nonneg hf hϑ) (fireIntensity_nonneg p (e 0))
      have hpos : 0 < growth p 1 * (e 1 / p.capacity 1) := mul_pos hgT (div_pos hT (hK 1))
      unfold treeRate at hb0
      exact hR1.2 (by nlinarith)
    · right
      have hG : 0 < e 0 := by
        refine he0.lt_of_ne fun h0 => hne ?_
        ext i; fin_cases i
        · simpa [desert] using h0.symm
        · simpa [desert] using hT.symm
      have ha0 : grassRate p e = 0 := by
        have := field_apply_zero p e
        rw [hFe, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hG.ne'
      have hpos : 0 < growth p 0 * (e 0 / p.capacity 0) := mul_pos hgG (div_pos hG (hK 0))
      unfold grassRate at ha0
      rw [← hT, mul_zero] at ha0
      exact hR2.2 (by nlinarith)

end WantedExt.Biology.TreeGrassFireThresholdStabilityWanted
