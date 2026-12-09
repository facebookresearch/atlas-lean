/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace WantedExt.Biology.KermackMcKendrickDoseThresholdWanted

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The cumulative incidence response `f(y) = 1 - exp(-y)`. -/
noncomputable def doseResponse (y : ℝ) : ℝ := 1 - Real.exp (-y)

/-- The response averaged over nonnegative host resistances, with the positive part
applied before the incidence response. -/
noncomputable def resistanceResponse (ν : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ m in Ici 0, doseResponse (max (y - m) 0) ∂ν

/-- A host infected at time $r \ge 0$ with resistance $m \ge 0$ becomes infective at time
$t \ge r$: the dose $\int_r^t I(s)\,ds$ accumulated from the force of infection $I$ equals $m$ at
$t$ and stays below $m$ on $[r, t)$. The first-reaching convention distinguishes onset from later
equality on a dose plateau; zero resistance gives immediate onset. -/
def BecomesInfectiveAt (I : ℝ → ℝ) (r m t : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ m ∧ r ≤ t ∧ (∫ s in r..t, I s) = m ∧
    ∀ u ∈ Ico r t, (∫ s in r..u, I s) < m

/-- Fixed positive resistance is a Dirac law. -/
def IsFixedResistance (ν : Measure ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ν = Measure.dirac m

/-- Distributed resistance has a continuous nonnegative, normalized density on `[0, ∞)`.
Values of its real-valued extension on negative arguments are immaterial. -/
def IsDistributedResistance (ν : Measure ℝ) (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ici 0) ∧ (∀ m ∈ Ici 0, 0 ≤ σ m) ∧
    IntegrableOn σ (Ici 0) ∧ (∫ m in Ici 0, σ m) = 1 ∧
    ν = (volume.restrict (Ici 0)).withDensity (fun m => ENNReal.ofReal (σ m))

/-- The extended limit of a nonnegative, nondecreasing cumulative force on `[0, ∞)`. -/
noncomputable def cumulativeLimit (J : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (J t)

/-- `S₀ exp(-J∞)`, with the convention `exp(-∞) = 0`. -/
noncomputable def finalSusceptibles (S₀ : ℝ) (Jinf : ℝ≥0∞) : ℝ :=
  if Jinf = ⊤ then 0 else S₀ * Real.exp (-Jinf.toReal)

/-- The basic reproduction number without resistance,
$\mathcal R_0 = S_0 \int_0^\infty P(a) \kappa(a)\,da$, as a value in $[0, \infty]$: negative values
of $S_0$ and of $P(a) \kappa(a)$ count as $0$, and it is infinite when the integral diverges. -/
noncomputable def basicReproductionNumber (S₀ : ℝ) (P κ : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal S₀ * ∫⁻ a in Ici 0, ENNReal.ofReal (P a * κ a)

/-- **Kermack–McKendrick epidemic with infectivity age and dose-threshold resistance.**
`I` denotes force of infection. The susceptible differential law and the definition of
cumulative force give `S(t) = S(0) exp(-J(t))`; accumulated dose between infection and onset
is `J(t) - J(r)`. The Volterra equation averages the thresholded incidence over the
probability law `ν`, and specializes to fixed positive resistance and to a continuous
resistance density. The cumulative forces have extended limits, and the susceptible limit
is `S(0) exp(-J∞)`. The reproduction number is defined without imposing global integrability.

This statement records the defining laws as hypotheses and their formulas as conclusions;
it asserts no existence or final-size threshold theorem. All time and age conditions concern
`[0, ∞)`, with the differential law on its interior. Continuity of `S` at the initial time
and local integrability make the integrated differential law meaningful. The integral
hypotheses explicitly rule out undefined Bochner integrals. Survival normalization `P(0)=1`
and continuity of `J₀` are as in Section 2.1 and after (2.23), respectively. Onset uses the
first-reaching convention at a possible dose plateau.

Source: Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical
Biology 92 (2026), 33, https://doi.org/10.1007/s00285-026-02348-8;
numbering as in arXiv:2409.17278, Sections 2 and 4, especially (2.3), (2.12)–(2.23),
(4.6) and (4.13); extended-limit notation is (1.5)–(1.7), and the reproduction number is
(3.4) and (4.15). -/
public theorem_wanted dose_threshold_epidemic
    (S I J J₀ P κ : ℝ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνsupport : ν (Iio 0) = 0)
    (hS₀ : 0 ≤ S 0) (hScont : ContinuousOn S (Ici 0))
    (hSderiv : ∀ t, 0 < t → HasDerivAt S (-(S t * I t)) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    (hP : ∀ a, 0 ≤ a → 0 ≤ P a ∧ P a ≤ 1)
    (hPmono : AntitoneOn P (Ici 0)) (hP₀ : P 0 = 1)
    (hκmeas : AEStronglyMeasurable κ (volume.restrict (Ici 0)))
    (hκnonneg : ∀ᵐ a ∂volume.restrict (Ici 0), 0 ≤ κ a)
    (hκbounded : eLpNormEssSup κ (volume.restrict (Ici 0)) < ⊤)
    (hJ₀cont : ContinuousOn J₀ (Ici 0))
    (hJ₀mono : MonotoneOn J₀ (Ici 0)) (hJ₀zero : J₀ 0 = 0)
    (hνint : ∀ y, 0 ≤ y →
      IntegrableOn (fun m => doseResponse (max (y - m) 0)) (Ici 0) ν)
    (hvolterraInt : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun a => S 0 * resistanceResponse ν (J (t - a)) * P a * κ a) volume 0 t)
    (hvolterra : ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t, S 0 * resistanceResponse ν (J (t - a)) * P a * κ a) + J₀ t) :
    (∀ t, 0 ≤ t → S t = S 0 * Real.exp (-J t)) ∧
    (∀ r t, 0 ≤ r → r ≤ t → (∫ s in r..t, I s) = J t - J r) ∧
    (∀ r m t, BecomesInfectiveAt I r m t ↔
      0 ≤ r ∧ 0 ≤ m ∧ r ≤ t ∧ J t - J r = m ∧
        ∀ u ∈ Ico r t, J u - J r < m) ∧
    Tendsto (fun t => ENNReal.ofReal (J₀ t)) atTop (𝓝 (cumulativeLimit J₀)) ∧
    Tendsto (fun t => ENNReal.ofReal (J t)) atTop (𝓝 (cumulativeLimit J)) ∧
    Tendsto S atTop (𝓝 (finalSusceptibles (S 0) (cumulativeLimit J))) ∧
    (∀ m, IsFixedResistance ν m → ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t,
        S 0 * doseResponse (max (J (t - a) - m) 0) * P a * κ a) + J₀ t) ∧
    (∀ σ, IsDistributedResistance ν σ → ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t,
        S 0 * (∫ m in Ici 0, doseResponse (max (J (t - a) - m) 0) * σ m) *
          P a * κ a) + J₀ t) ∧
    (IntegrableOn (fun a => P a * κ a) (Ici 0) →
      basicReproductionNumber (S 0) P κ =
        ENNReal.ofReal (S 0 * ∫ a in Ici 0, P a * κ a))

end WantedExt.Biology.KermackMcKendrickDoseThresholdWanted
