/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Delayed mutual information under a von Mises phase ansatz -/

@[expose] public section

namespace WantedExt.Biology.DelayedMutualInformationWanted

open Filter MeasureTheory Set MetaMathlibExt
open scoped Topology

/-- Angle-length product measure on representatives `(0, 2π]` of each phase in
`ℝ / (2πℤ)`. Each phase class has exactly one such representative. The reference
measure is unnormalized Lebesgue measure in each angle, so a uniform marginal
has density `1 / (2π)`. -/
noncomputable def phasePairMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 (2 * Real.pi))).prod
    (volume.restrict (Ioc 0 (2 * Real.pi)))

/-- For real numbers $\kappa$, $\mu$, $x$ and $y$, the lagged von Mises joint density relative to
angle-length measure is $\exp(\kappa\cos(y - x - \mu)) / ((2\pi)^2 I_0(\kappa))$, where $I_0$ is the
modified Bessel function of the first kind of order $0$.

Source: C. Kirst, M. Timme and D. Battaglia, "Dynamic information routing in complex networks",
Nature Communications 7 (2016), 11061, Supplementary Note 4, eqs. (65)–(67). -/
noncomputable def vonMisesJointDensity (κ μ x y : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (y - x - μ)) /
    ((2 * Real.pi) ^ 2 * modifiedBesselI 0 κ)

/-- For a real number $\kappa$, the concentration formula for information sharing is
$\kappa I_1(\kappa)/I_0(\kappa) - \log I_0(\kappa)$, where $I_0$ and $I_1$ are the modified Bessel
functions of the first kind of orders $0$ and $1$, and $\log$ is the natural logarithm.

Source: C. Kirst, M. Timme and D. Battaglia, "Dynamic information routing in complex networks",
Nature Communications 7 (2016), 11061, Equation (4). -/
noncomputable def concentrationInformation (κ : ℝ) : ℝ :=
  κ * modifiedBesselI 1 κ / modifiedBesselI 0 κ - Real.log (modifiedBesselI 0 κ)

/-- Let `P d` be the joint law, on the angle representatives above, of the first phase at time
`t` and the second at time `t + d`. Under the von Mises ansatz `hP`, with lagged concentration
`κ d ≥ 0` and offset `μ d`, the delayed mutual information at lag `d`, the Kullback–Leibler
divergence of `P d` from the product of its marginals, equals `κ I₁(κ) / I₀(κ) - log I₀(κ)` at
`κ = κ d`, in nats, for every real lag.

The concentration function vanishes at zero and is strictly increasing on
`[0, ∞)`. At zero its asymptotic equivalence to `κ² / 4` is taken through
positive concentrations, within the nonnegative domain. At infinity it is
asymptotically equivalent to `log(2πκ / exp(1)) / 2`; the additive error also
tends to zero.

Source: C. Kirst, M. Timme and D. Battaglia, "Dynamic information routing in
complex networks", Nature Communications 7 (2016), 11061, Equation (4),
Supplementary Note 4 and Methods ("Analytic derivation of the dMI and dTE
curves"), https://doi.org/10.1038/ncomms11061. The source does not prove that this function
vanishes at 0, is strictly increasing on [0, ∞), or its behaviour as κ → 0⁺ and κ → ∞. -/
theorem_wanted delayedMutualInformation_vonMises
    (κ μ : ℝ → ℝ) (P : ℝ → Measure (ℝ × ℝ)) (hκ : ∀ d : ℝ, 0 ≤ κ d)
    (hP : ∀ d : ℝ, P d = phasePairMeasure.withDensity fun z =>
      ENNReal.ofReal (vonMisesJointDensity (κ d) (μ d) z.1 z.2)) :
    (∀ d : ℝ, InformationTheory.klDiv (P d) (((P d).map Prod.fst).prod ((P d).map Prod.snd)) =
      ENNReal.ofReal (concentrationInformation (κ d))) ∧
    concentrationInformation 0 = 0 ∧
    StrictMonoOn concentrationInformation (Ici 0) ∧
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ)) concentrationInformation
      (fun k : ℝ => k ^ 2 / 4) ∧
    Asymptotics.IsEquivalent atTop concentrationInformation
      (fun k : ℝ => Real.log (2 * Real.pi * k / Real.exp 1) / 2) ∧
    Tendsto (fun k : ℝ =>
      concentrationInformation k - Real.log (2 * Real.pi * k / Real.exp 1) / 2)
      atTop (𝓝 0)

end WantedExt.Biology.DelayedMutualInformationWanted
