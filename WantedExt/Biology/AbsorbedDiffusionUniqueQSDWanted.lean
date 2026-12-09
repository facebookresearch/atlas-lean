/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted

open MeasureTheory Filter Set Topology
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

noncomputable section

/-- The open positive box $B_R^+=(0,R)^d$. -/
def positiveBox (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ i, 0 < z i ∧ z i < R}

/-- H4: for some $C,\gamma,R_*>0$, the weighted diffusion energy tends to zero
at spatial infinity in the open orthant and the generator of $V$ is at most
$-C V^{\gamma+1}$ outside $B_{R_*}^+$. Powers have real exponents; derivatives
are taken within the closed orthant, as in H1--H3. -/
def ComingDownFromInfinityHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ C γ Rstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < Rstar ∧
    Tendsto (fun z => V z ^ (-γ - 2) *
      ∑ i, a i (z i) * |coordinateDerivative d V i z| ^ 2)
      (spatialInfinity d (orthant d)) (𝓝 0) ∧
    ∀ z ∈ orthant d, z ∉ positiveBox d Rstar →
      (∑ i, a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z) / 2 +
        driftDerivative d b V z ≤ -C * V z ^ (γ + 1)

/-- Exit from $\mathcal U\setminus B_R^+$, including either box entry or absorption.
The value is infinity if the path never exits. -/
def boxExitTime (d : ℕ) (R : ℝ) (ω : Path d) : ℝ≥0∞ :=
  hittingAfter (fun (t : ℝ≥0) (ω : Path d) => ω t)
    (orthant d \ positiveBox d R)ᶜ 0 ω

/-- The extended expectation of $e^{\lambda T_R}$ under the law started at `x`.
An infinite exit time contributes infinity. -/
def exponentialExitMoment (d : ℕ) (P : orthant d → Measure (Path d))
    (lambda R : ℝ) (x : orthant d) : ℝ≥0∞ :=
  ∫⁻ ω, if boxExitTime d R ω = ⊤ then ⊤
    else ENNReal.ofReal (Real.exp (lambda * (boxExitTime d R ω).toReal)) ∂P x

/-- Under H1--H4, the absorbed diffusion comes down from infinity, has a unique QSD,
and converges to it at the sharp rate for every initial probability law on the open
orthant, with no compact-support condition. For every $\lambda>0$ some positive box
has uniformly bounded exponential exit moments over all starting points outside it.
Survival has positive probability at every finite time for every initial probability.

The QSD and rates are chosen together; the final time-set clause retains exactly the
sharpness formulation of the prerequisite existence statement. Thus $r_1$ is its
sharp rate, with a common $0<\varepsilon_0\le r_1$.
The positive dimension and measurable family of global continuous absorbed martingale
laws are explicit. Spatial infinity uses the prerequisite's sup-norm filter.

Source: Alexandru Hening, Weiwei Qi, Zhongwei Shen and Yingfei Yi,
"Quasi-stationary distributions of multi-dimensional diffusion processes",
arXiv:2102.05785, Theorems A and B, assumption H4 and the definition of $T_R$;
https://doi.org/10.48550/arXiv.2102.05785. Published as "Quasi-Stationary
Distributions of Absorbed Singular Diffusion Processes in Higher Dimensions",
J. Dyn. Differ. Equ. (2026). -/
theorem_wanted absorbedDiffusion_uniqueQSD_of_comingDownFromInfinity
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V)
    (hH4 : ComingDownFromInfinityHypotheses d a b V)
    (P : orthant d → Measure (Path d)) (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    (∀ lambda : ℝ, 0 < lambda → ∃ (R : ℝ) (M : ℝ≥0∞), 0 < R ∧ M < ⊤ ∧
      ∀ x : orthant d, x.val ∉ positiveBox d R →
        exponentialExitMoment d P lambda R x ≤ M) ∧
    ∃ (μ₁ : Measure (orthant d)) (r₁ ε₀ : ℝ),
      IsQSD d P μ₁ ∧ (∀ ν : Measure (orthant d), IsQSD d P ν → ν = μ₁) ∧
      0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ μ : Measure (orthant d), IsProbabilityMeasure μ →
        (∀ t : ℝ≥0, 0 < killedLaw d P μ t univ) ∧
        ∀ f : orthant d →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |survivalExpectation d P μ f t - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : orthant d →ᵇ ℝ, ∀ᵐ x ∂orthantVolume d,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |survivalExpectation d P (Measure.dirac x) f t.toNNReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop))

end

end WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted
