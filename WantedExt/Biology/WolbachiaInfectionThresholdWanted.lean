/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Wolbachia infection-frequency threshold -/

@[expose] public section

namespace WantedExt.Biology.WolbachiaInfectionThresholdWanted

open Filter Set
open scoped Topology

/-- Nonnegative infected and uninfected populations, with positive total population. -/
def Admissible (q : ℝ × ℝ) : Prop :=
  0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 < q.1 + q.2

/-- Perfect maternal transmission, complete cytoplasmic incompatibility and equal sex ratio. -/
noncomputable def vectorField (bI bU δI δU d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((bI - δI) * q.1 - d * q.1 * (q.1 + q.2),
    bU * (q.2 / (q.1 + q.2)) * q.2 - δU * q.2 - d * q.2 * (q.1 + q.2))

/-- A differentiable forward trajectory in the biological domain; derivatives at zero are
two-sided, using an extension to real time. -/
def IsSolution (f : (ℝ × ℝ) → ℝ × ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, 0 ≤ t → Admissible (z t) ∧ HasDerivAt z (f (z t)) t

noncomputable def frequency (q : ℝ × ℝ) : ℝ := q.1 / (q.1 + q.2)

noncomputable def kappa (bI δI d : ℝ) : ℝ := (bI - δI) / d

noncomputable def threshold (bI bU δI δU : ℝ) : ℝ :=
  1 - (bI - δI + δU) / bU

noncomputable def uninfectedEquilibrium (bU δU d : ℝ) : ℝ × ℝ :=
  (0, (bU - δU) / d)

noncomputable def infectedEquilibrium (bI δI d : ℝ) : ℝ × ℝ :=
  (kappa bI δI d, 0)

noncomputable def coexistenceEquilibrium (bI bU δI δU d : ℝ) : ℝ × ℝ :=
  (kappa bI δI d * (bU - δU - bI + δI) / bU,
    kappa bI δI d * (bI - δI + δU) / bU)

noncomputable def separatrixSlope (bI bU δI δU : ℝ) : ℝ :=
  (bI - δI + δU) / (bU - bI + δI - δU)

def IsEquilibrium (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  Admissible e ∧ f e = 0

/-- Lyapunov stability and attraction from a neighbourhood, relative to `Admissible`. -/
def IsLocallyAsymptoticallyStable (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  IsEquilibrium f e ∧
    (∀ ε > 0, ∃ η > 0, ∀ z : ℝ → ℝ × ℝ, IsSolution f z → ‖z 0 - e‖ < η →
      ∀ t, 0 ≤ t → ‖z t - e‖ < ε) ∧
    (∃ η > 0, ∀ z : ℝ → ℝ × ℝ, IsSolution f z → ‖z 0 - e‖ < η →
      Tendsto z atTop (𝓝 e))

/-- A hyperbolic saddle: the derivative has a negative and a positive real eigenvalue. -/
def IsSaddle (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  IsEquilibrium f e ∧
    ∃ (J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a b : ℝ) (v w : ℝ × ℝ),
      HasFDerivAt f J e ∧ a < 0 ∧ 0 < b ∧
        Module.End.HasEigenvector J.toLinearMap a v ∧
        Module.End.HasEigenvector J.toLinearMap b w

/-- Wolbachia infection-frequency threshold for the two-population model with perfect maternal
transmission, complete cytoplasmic incompatibility and equal sex ratio. Birth and death rates
are nonnegative, with positive common density-dependent death rate `d`; nonnegativity of `δI`
and positivity of both birth rates follow from the displayed hypotheses. Solutions are forward
global, differentiable and confined to nonnegative populations with positive total population;
their existence from every admissible initial state is included.

Under strict fitness cost the only admissible equilibria are the locally asymptotically stable
uninfected and infected states and the hyperbolic coexistence saddle. Frequency satisfies Eq. 5;
above the threshold it increases to one, and strictly below it positive frequency decreases to
zero. Strict increase excludes initial frequency one, whose trajectory is already fixed in
frequency. Eq. 6 gives the invariant separatrix and the exact basins on its two sides; trajectories
on it converge to the coexistence state. Equal birth and death rates give the no-cost refinement:
zero threshold, coincidence of coexistence and uninfected equilibria, and fixation from every
positive initial frequency.

Source: L. Hu, C. Yang, Y. Hui et al., "Mosquito control based on pesticides and endosymbiotic
bacterium Wolbachia", Bulletin of Mathematical Biology (2021), Eqs. 1, 2, 5 and 6,
https://doi.org/10.1007/s11538-021-00881-9. The parameter and population domain makes explicit the
biological interpretation of the rates and excludes extinction, where frequency is undefined. -/
public theorem_wanted infection_frequency_threshold (bI bU δI δU d : ℝ)
    (hd : 0 < d) (hδU : 0 ≤ δU) (hbI : d + δI < bI) (hbU : d + δU < bU)
    (hbirthCost : bI ≤ bU) (hdeathCost : δU ≤ δI) :
    let f := vectorField bI bU δI δU d
    let pstar := threshold bI bU δI δU
    let E1 := uninfectedEquilibrium bU δU d
    let E2 := infectedEquilibrium bI δI d
    let E3 := coexistenceEquilibrium bI bU δI δU d
    let r := separatrixSlope bI bU δI δU
    (∀ q : ℝ × ℝ, Admissible q →
      ∃ z : ℝ → ℝ × ℝ, IsSolution f z ∧ z 0 = q) ∧
    (∀ z : ℝ → ℝ × ℝ, IsSolution f z →
      let p := fun t => frequency (z t)
      (∀ t, 0 ≤ t → p t ∈ Icc 0 1 ∧
        HasDerivAt p (p t * (1 - p t) * (bI - δI + δU - bU * (1 - p t))) t ∧
        p t * (1 - p t) * (bI - δI + δU - bU * (1 - p t)) =
          bU * p t * (1 - p t) * (p t - pstar)) ∧
      (pstar < p 0 → MonotoneOn p (Ici 0) ∧ Tendsto p atTop (𝓝 1) ∧
        (p 0 < 1 → StrictMonoOn p (Ici 0))) ∧
      (0 < p 0 ∧ p 0 < pstar → StrictAntiOn p (Ici 0) ∧ Tendsto p atTop (𝓝 0)) ∧
      (p 0 = 1 → ∀ t, 0 ≤ t → p t = 1)) ∧
    (0 < bU - bI + δI - δU →
      0 < pstar ∧ pstar < 1 ∧
      (∀ q : ℝ × ℝ, IsEquilibrium f q ↔ q = E1 ∨ q = E2 ∨ q = E3) ∧
      IsLocallyAsymptoticallyStable f E1 ∧ IsLocallyAsymptoticallyStable f E2 ∧
      IsSaddle f E3 ∧
      (∀ q : ℝ × ℝ, Admissible q →
        (frequency q = pstar ↔ q.2 = r * q.1) ∧
        (frequency q < pstar ↔ r * q.1 < q.2) ∧
        (pstar < frequency q ↔ q.2 < r * q.1)) ∧
      (∀ z : ℝ → ℝ × ℝ, IsSolution f z →
        (Tendsto z atTop (𝓝 E1) ↔ r * (z 0).1 < (z 0).2) ∧
        (Tendsto z atTop (𝓝 E2) ↔ (z 0).2 < r * (z 0).1) ∧
        ((z 0).2 = r * (z 0).1 →
          (∀ t, 0 ≤ t → (z t).2 = r * (z t).1 ∧ frequency (z t) = pstar) ∧
          Tendsto z atTop (𝓝 E3)))) ∧
    (bU = bI → δI = δU → pstar = 0 ∧ E3 = E1 ∧
      ∀ z : ℝ → ℝ × ℝ, IsSolution f z →
        let p := fun t => frequency (z t)
        (∀ t, 0 ≤ t → HasDerivAt p (bU * p t ^ 2 * (1 - p t)) t) ∧
        (0 < p 0 → Tendsto p atTop (𝓝 1)))

end WantedExt.Biology.WolbachiaInfectionThresholdWanted
