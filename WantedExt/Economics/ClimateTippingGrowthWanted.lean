/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Growth model with an endogenous climate tipping hazard
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WantedExt.Economics.ClimateTippingGrowthWanted

structure GrowthPath where
  capital : ℝ → ℝ
  carbon : ℝ → ℝ
  fossil : ℝ → ℝ
  renewable : ℝ → ℝ
  consumption : ℝ → ℝ

structure ContingentPlan where
  tipPath : ℝ → GrowthPath
  noTipPath : GrowthPath

structure TippingGrowthData where
  efficiency : ℝ → ℝ
  damageFactor : ℝ → ℝ → ℝ
  output : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  survival : (ℝ → ℝ) → ℝ → ℝ
  density : (ℝ → ℝ) → ℝ → ℝ
  IsFeasiblePath : ℝ → GrowthPath → Prop
  IsFeasibleNoTip : GrowthPath → Prop
  HasWelfare : GrowthPath → ℝ → Prop
  IsPlan : ContingentPlan → Prop
  HasExpectedWelfare : ContingentPlan → ℝ → Prop
  IsOptimalPlan : ContingentPlan → Prop

/-- **Growth model with an endogenous climate tipping hazard.** For labour-augmenting
progress rate `gBar > 0`, TFP drop size `0 < Δ < 1`, adjustment speed `φ > 0`, damage
coefficient `χ > 0`, energy costs `dF, dX > 0`, depreciation `δ > 0`, carbon decay `γ > 0`,
time preference `ρBar > 0`, elasticity parameter `1 / η > 0` and initial stocks `K₀, P₀ ≥ 0`,
given a tipping hazard `hazard`, a production function `production` and a utility `utility`
satisfying the hypotheses below, the definition specifies the van der Ploeg–de Zeeuw growth
model derived from them: labour efficiency $A(t) = e^{gBar·t}$; TFP factor $B(T, t) = 1$
for $t < T$ and $B(T, t) = 1 - Δ(1 - e^{-φ(t-T)})$ for $t ≥ T$ at tipping date $T > 0$;
hazard `hazard` strictly increasing and continuous on $[0, ∞)$ with `hazard P ≥ 0` for
`P ≥ 0`; production `production` concave on nonnegative inputs with constant returns
$G(tK, tF, tX, tE) = t·G(K, F, X, E)$ for $t ≥ 0$; output $Q = e^{-χP}·B·G(K, F, X, A)$
with $L = 1$; utility `utility` on $C > 0$, concave, twice differentiable, with $U' > 0$,
$U'' < 0$ and constant elasticity of intertemporal substitution
$-U'(C)/(C·U''(C)) = 1/η$.

Exactly, along a carbon path $P$ the tipping date has survival function
$S_P(t) = e^{-\int_0^t H(P(s))\,ds}$ for $t ≥ 0$ whenever $H ∘ P$ is interval-integrable
on $[0, t]$, and density $f_P(t) = H(P(t))·S_P(t)$. The exact conditional probability of a
tip in $(t, t+h]$ given no tip by $t$ is $1 - e^{-\int_t^{t+h} H(P(s))\,ds}$; its first-order
approximation is $H(P(t))·h$, which holds at every $t ≥ 0$ where $H ∘ P$ is continuous, in
particular along feasible paths when the pre-tip carbon path is continuous. A feasible path
at $T$ has nonnegative capital, carbon, fossil use and renewables, strictly positive
consumption on $[0, ∞)$, starts at $K(0) = K_0$ and $P(0) = P_0$, has measurable paths, and
satisfies the capital and carbon dynamics in integral form
$K(t) = K_0 + \int_0^t (Q - d_F F - d_X X - C - δK)\,ds$ and
$P(t) = P_0 + \int_0^t (F/A - γP)\,ds$ for every $t ≥ 0$ with interval-integrable
right-hand sides, so fossil use, renewables and consumption may jump; fossil use is measured
in carbon so emissions per unit fall at rate $gBar$ along the balanced growth trajectory.
A feasible no-tip path satisfies the same conditions with $B = 1$ always. Welfare is
$W = \int_0^∞ e^{-ρBar·t}U(C(t))\,dt$ when consumption is positive on $[0, ∞)$ and the
discounted flow is integrable, so utility is only evaluated where it is pinned down. A plan
gives the followed path for each $T > 0$ plus the no-tip path, all feasible, agreeing across
dates before the tip. Its expected welfare is
$EW = \int_0^∞ W(T)f(T)\,dT + (1 - \int_0^∞ f(T)\,dT)·W_{never}$, where $1 - \int f$ is the
never-tip (survival-at-infinity) probability weighting the welfare of the no-tip path, so
plans with finite cumulative hazard are valued through their no-tip branch with no
almost-sure-tip requirement. An optimal plan maximizes expected welfare over all plans; no
existence of an optimum is asserted.

Nonnegativity, strictly positive consumption, the signs of the initial stocks, hazard
nonnegativity and continuity, the concavity domains, the constant-returns scaling, twice
differentiability with the stated derivative signs, the exact survival–density form with its
time and integrability conditions, the integral dynamics with measurability, plan coherence
and the no-tip branch are the standard reading of the source's terse statement. The page's
prose definition of the social cost of carbon is not formalized here.

Source: F. van der Ploeg and A. de Zeeuw, "Climate tipping and economic growth: precautionary
capital and the price of carbon", _Journal of the European Economic Association_
16(5):1577–1617, 2018, https://doi.org/10.1093/jeea/jvx036; author's accepted manuscript,
Section 2, equations (1)–(4) and footnote 9.
-/
def_wanted climateTippingGrowthModel (gBar Δ φ χ dF dX δ γ ρBar η K₀ P₀ : ℝ)
    (hazard : ℝ → ℝ) (production : ℝ → ℝ → ℝ → ℝ → ℝ) (utility : ℝ → ℝ)
    (_hg : 0 < gBar) (_hΔ : 0 < Δ ∧ Δ < 1) (_hφ : 0 < φ) (_hχ : 0 < χ)
    (_hdF : 0 < dF) (_hdX : 0 < dX) (_hδ : 0 < δ) (_hγ : 0 < γ)
    (_hρ : 0 < ρBar) (_hη : 0 < 1 / η) (_hK₀ : 0 ≤ K₀) (_hP₀ : 0 ≤ P₀)
    (_hH : StrictMonoOn hazard (Ici 0) ∧ (∀ P : ℝ, 0 ≤ P → 0 ≤ hazard P) ∧
      ContinuousOn hazard (Ici 0))
    (_hGconc : ConcaveOn ℝ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}
      (fun x => production (x 0) (x 1) (x 2) (x 3)))
    (_hGcrs : ∀ t K F X E : ℝ, 0 ≤ t → 0 ≤ K → 0 ≤ F → 0 ≤ X → 0 ≤ E →
      production (t * K) (t * F) (t * X) (t * E) = t * production K F X E)
    (_hUconc : ConcaveOn ℝ (Ioi 0) utility)
    (_hUsmooth : ContDiffOn ℝ 2 utility (Ioi 0) ∧
      ∀ c ∈ Ioi (0 : ℝ), 0 < deriv utility c ∧
        deriv (deriv utility) c < 0 ∧
        -(deriv utility c) / (c * deriv (deriv utility) c) = 1 / η) :
    { data : TippingGrowthData //
      (∀ t : ℝ, data.efficiency t = Real.exp (gBar * t)) ∧
      (∀ T t : ℝ, 0 < T →
        data.damageFactor T t =
          if t < T then 1 else 1 - Δ * (1 - Real.exp (-φ * (t - T)))) ∧
      (∀ P B K F X E : ℝ,
        data.output P B K F X E =
          Real.exp (-χ * P) * B * production K F X E) ∧
      (∀ P : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => hazard (P s)) volume 0 t →
        data.survival P t =
          Real.exp (-(∫ s in (0 : ℝ)..t, hazard (P s)))) ∧
      (∀ P : ℝ → ℝ, ∀ t : ℝ,
        data.density P t = hazard (P t) * data.survival P t) ∧
      (∀ T : ℝ, ∀ p : GrowthPath, data.IsFeasiblePath T p ↔
        0 < T ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.capital t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.carbon t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.fossil t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.renewable t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < p.consumption t) ∧
        p.capital 0 = K₀ ∧ p.carbon 0 = P₀ ∧
        AEStronglyMeasurable p.capital (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.carbon (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.fossil (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.renewable (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.consumption (volume.restrict (Ici 0)) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s => data.output (p.carbon s) (data.damageFactor T s) (p.capital s)
              (p.fossil s) (p.renewable s) (data.efficiency s)
              - dF * p.fossil s - dX * p.renewable s - p.consumption s
              - δ * p.capital s) volume 0 t ∧
          IntervalIntegrable
            (fun s => p.fossil s / data.efficiency s - γ * p.carbon s)
            volume 0 t ∧
          p.capital t = K₀ + ∫ s in (0 : ℝ)..t,
            (data.output (p.carbon s) (data.damageFactor T s) (p.capital s)
              (p.fossil s) (p.renewable s) (data.efficiency s)
              - dF * p.fossil s - dX * p.renewable s - p.consumption s
              - δ * p.capital s) ∧
          p.carbon t = P₀ + ∫ s in (0 : ℝ)..t,
            (p.fossil s / data.efficiency s - γ * p.carbon s)) ∧
      (∀ p : GrowthPath, data.IsFeasibleNoTip p ↔
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.capital t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.carbon t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.fossil t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ p.renewable t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < p.consumption t) ∧
        p.capital 0 = K₀ ∧ p.carbon 0 = P₀ ∧
        AEStronglyMeasurable p.capital (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.carbon (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.fossil (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.renewable (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable p.consumption (volume.restrict (Ici 0)) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s => data.output (p.carbon s) 1 (p.capital s)
              (p.fossil s) (p.renewable s) (data.efficiency s)
              - dF * p.fossil s - dX * p.renewable s - p.consumption s
              - δ * p.capital s) volume 0 t ∧
          IntervalIntegrable
            (fun s => p.fossil s / data.efficiency s - γ * p.carbon s)
            volume 0 t ∧
          p.capital t = K₀ + ∫ s in (0 : ℝ)..t,
            (data.output (p.carbon s) 1 (p.capital s)
              (p.fossil s) (p.renewable s) (data.efficiency s)
              - dF * p.fossil s - dX * p.renewable s - p.consumption s
              - δ * p.capital s) ∧
          p.carbon t = P₀ + ∫ s in (0 : ℝ)..t,
            (p.fossil s / data.efficiency s - γ * p.carbon s)) ∧
      (∀ p : GrowthPath, ∀ W : ℝ, data.HasWelfare p W ↔
        (∀ t : ℝ, 0 ≤ t → 0 < p.consumption t) ∧
        IntegrableOn
          (fun t => Real.exp (-ρBar * t) * utility (p.consumption t))
          (Ici 0) ∧
        W = ∫ t in Ici (0 : ℝ),
          Real.exp (-ρBar * t) * utility (p.consumption t)) ∧
      (∀ plan : ContingentPlan, data.IsPlan plan ↔
        (∀ T : ℝ, 0 < T → data.IsFeasiblePath T (plan.tipPath T)) ∧
        data.IsFeasibleNoTip plan.noTipPath ∧
        (∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ → ∀ t : ℝ, t < min T₁ T₂ →
          (plan.tipPath T₁).capital t = (plan.tipPath T₂).capital t ∧
          (plan.tipPath T₁).carbon t = (plan.tipPath T₂).carbon t ∧
          (plan.tipPath T₁).fossil t = (plan.tipPath T₂).fossil t ∧
          (plan.tipPath T₁).renewable t = (plan.tipPath T₂).renewable t ∧
          (plan.tipPath T₁).consumption t = (plan.tipPath T₂).consumption t) ∧
        (∀ T : ℝ, 0 < T → ∀ t : ℝ, t < T →
          (plan.tipPath T).capital t = plan.noTipPath.capital t ∧
          (plan.tipPath T).carbon t = plan.noTipPath.carbon t ∧
          (plan.tipPath T).fossil t = plan.noTipPath.fossil t ∧
          (plan.tipPath T).renewable t = plan.noTipPath.renewable t ∧
          (plan.tipPath T).consumption t = plan.noTipPath.consumption t)) ∧
      (∀ plan : ContingentPlan, ∀ EW : ℝ, data.HasExpectedWelfare plan EW ↔
        data.IsPlan plan ∧
        ∃ Wsec : ℝ → ℝ,
          (∀ T : ℝ, 0 < T → data.HasWelfare (plan.tipPath T) (Wsec T)) ∧
          (∀ t : ℝ, 0 ≤ t →
            IntervalIntegrable (fun s => hazard (plan.noTipPath.carbon s))
              volume 0 t) ∧
          IntegrableOn (data.density plan.noTipPath.carbon) (Ioi 0) ∧
          IntegrableOn
            (fun t => Wsec t * data.density plan.noTipPath.carbon t)
            (Ioi 0) ∧
          ∃ Wnever : ℝ, data.HasWelfare plan.noTipPath Wnever ∧
            EW = (∫ t in Ioi (0 : ℝ),
              Wsec t * data.density plan.noTipPath.carbon t) +
              (1 - (∫ t in Ioi (0 : ℝ),
                data.density plan.noTipPath.carbon t)) * Wnever) ∧
      (∀ plan : ContingentPlan, data.IsOptimalPlan plan ↔
        data.IsPlan plan ∧
        ∃ EW : ℝ, data.HasExpectedWelfare plan EW ∧
          ∀ plan' : ContingentPlan, ∀ EW' : ℝ,
            data.IsPlan plan' → data.HasExpectedWelfare plan' EW' →
              EW' ≤ EW) }

end WantedExt.Economics.ClimateTippingGrowthWanted
