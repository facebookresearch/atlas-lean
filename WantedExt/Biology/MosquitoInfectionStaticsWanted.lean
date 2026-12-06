/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Mosquito infection statics and the entomological inoculation rate -/

@[expose] public section

namespace WantedExt.Biology.MosquitoInfectionStaticsWanted

open MeasureTheory ProbabilityTheory Set

/-- Survival past age `A` for an exponential lifetime with mortality rate `g > 0`. -/
noncomputable def survival (g A : ℝ) : ℝ :=
  1 - cdf (expMeasure g) A

/-- Probability of at least one event by age `A` at constant nonnegative rate `r`.
At rate zero no event occurs. -/
noncomputable def everEvent (r A : ℝ) : ℝ :=
  if r ≤ 0 then 0 else cdf (expMeasure r) A

/-- Average over the stationary adult age distribution under constant emergence and mortality. -/
noncomputable def ageAverage (g : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ A : ℝ, F A ∂expMeasure g

/-- Fraction infectious after an incubation period `n`, with no clearance of infection.
Infection must have occurred at least `n` days before the current age. -/
noncomputable def infectiousFraction (g a c X n : ℝ) : ℝ :=
  ageAverage g (fun A => if n ≤ A then everEvent (a * c * X) (A - n) else 0)

/-- Infectious human bites per human per day. -/
noncomputable def eir (m g a c n X : ℝ) : ℝ :=
  m * a * infectiousFraction g a c X n

/-- Potential secondary human bites, using the lifetime remaining after incubation. -/
noncomputable def vectorialCapacity (m g a n : ℝ) : ℝ :=
  m * a ^ 2 * ∫ A in Ioi n, survival g A

/-- Fixed-prevalence sporozoite balance, including incubation survival and mortality. -/
noncomputable def infectiousChange (g a c X n z : ℝ) : ℝ :=
  a * c * X * (survival g n - z) - g * z

/-- Statics, EIR and constant-prevalence dynamics of the classic mosquito model.
Mortality and emergence are constant, human bites occur at random at rate `a = Q * f`,
and infection is acquired at rate `a * c * X` and never clears. Lifetimes and stationary
adult ages have exponential law `expMeasure g`; the mean lifespan is its expectation.
The zero human-biting and zero infection-probability cases are included.

The derivative at zero is the right derivative on the prevalence interval `[0, 1]`.
The approximation factor is a multiplicative identity, valid even when EIR is zero.
The dynamic clause concerns trajectories satisfying the fixed-prevalence balance
`infectiousChange`; its unique equilibrium is the stationary infectious fraction.

Source: D. L. Smith and F. E. McKenzie, "Statics and dynamics of malaria infection in
Anopheles mosquitoes", Malaria Journal 3 (2004), 13, Eqs. 1–8, 17–18 and
"EIR & Vectorial Capacity", https://doi.org/10.1186/1475-2875-3-13. -/
public theorem_wanted mosquitoInfectionStatics
    (g ε m f Q a c X n : ℝ)
    (hg : 0 < g) (hε : 0 ≤ ε) (hm : g * m = ε) (hf : 0 < f)
    (hQ : Q ∈ Icc 0 1) (ha : a = Q * f) (hc : c ∈ Icc 0 1)
    (hX : X ∈ Icc 0 1) (hn : 0 ≤ n) :
    let Y := ageAverage g (everEvent (a * c * X))
    let Z := infectiousFraction g a c X n
    let EIR := eir m g a c n X
    let C := vectorialCapacity m g a n
    m = ε / g ∧
    (∀ A : ℝ, 0 ≤ A → survival g A = Real.exp (-g * A)) ∧
    survival g 1 = Real.exp (-g) ∧
    ageAverage g (fun A => A) = 1 / g ∧
    a * ageAverage g (fun A => A) = a / g ∧
    (∀ A : ℝ, 0 ≤ A → everEvent a A = 1 - Real.exp (-a * A)) ∧
    ageAverage g (everEvent a) = a / (a + g) ∧
    (∀ A : ℝ, 0 ≤ A →
      everEvent (a * c * X) A = 1 - Real.exp (-(a * c * X) * A)) ∧
    Y = a * c * X / (g + a * c * X) ∧
    survival g n = Real.exp (-g * n) ∧
    Z = Y * survival g n ∧
    Z = a * c * X * Real.exp (-g * n) / (g + a * c * X) ∧
    EIR = m * a * Z ∧
    EIR = m * a ^ 2 * c * X * Real.exp (-g * n) / (g + a * c * X) ∧
    C = m * a ^ 2 * Real.exp (-g * n) / g ∧
    EIR = c * C * X * (g / (g + a * c * X)) ∧
    EIR ≤ c * C * X ∧
    HasDerivWithinAt (eir m g a c n) (c * C) (Icc 0 1) 0 ∧
    c * C * X = EIR * (1 + a * c * X / g) ∧
    (∀ z : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt z (infectiousChange g a c X n (z t)) t) →
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt z (a * c * X * (Real.exp (-g * n) - z t) - g * z t) t) ∧
    (∀ z : ℝ, infectiousChange g a c X n z = 0 ↔ z = Z)

end WantedExt.Biology.MosquitoInfectionStaticsWanted
