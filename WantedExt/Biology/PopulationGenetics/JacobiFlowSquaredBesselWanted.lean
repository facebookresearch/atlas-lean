/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.JacobiFlowSquaredBessel
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Conditional

/-!
# Disintegration of squared Bessel flows and the primitive Eve

The drivers below are the restrictions to cumulative rectangles needed by the equations.
The time and initial-label indices in independence assertions contain only the observed
coordinates: arbitrary extensions outside the flow's domain carry no probabilistic claim.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace JacobiFlow

private def twoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → ℝ) : Prop :=
  IsBrownianReal (fun t ω ↦ B ω t) P ∧ IsBrownianReal (fun t ω ↦ B ω (-t : ℝ)) P ∧
    IndepFun (fun ω (t : ℝ≥0) ↦ B ω t) (fun ω (t : ℝ≥0) ↦ B ω (-t : ℝ)) P

private def obs (Y : ℝ → ℝ → ℝ → ℝ) (p : {p : ℝ × ℝ × ℝ //
    0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.2 ∈ Icc 0 1}) : ℝ := Y p.1.1 p.1.2.1 p.1.2.2

/-- On a probability space, let a cumulative white noise drive a general BESQ flow of real
 dimension `d` and a total BESQ line of dimension `d+e` from `b>0`, strong for the same noise
and absorbed at zero. In the positive mass clock, following each line until collision and
then following the total gives a Jacobi `(d,e)` flow, strong for the projected driver (4.7).
Both this driver and the observed flow are independent of the total path. At each deterministic
initial time and label, every compatible solution for this driver agrees almost surely at all
later times. One is absorbing; zero is absorbing precisely under the killed convention.
Sources: Aïdékon, Hu and Shi, *The stochastic Jacobi flow*, arXiv:2306.12716v1,
Definition 4.4, Proposition 4.5 and Theorem 4.6 (4.10)–(4.12). -/
theorem_wanted squaredBessel_disintegration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d e b : ℝ) (hb : 0 < b) (killed : Bool)
    (W : ℝ → ℝ → Ω → ℝ) (S : Ω → ℝ → ℝ → ℝ → ℝ) (f : Ω → ℝ → ℝ)
    (hW : IsDriver P false W) (hS : IsFlow P false killed d 0 W S)
    (hf : IsLine P false true (d + e) 0 0 b W (fun t ω ↦ f ω t))
    (hstrong : StrongFrom P false 0 W (fun t ω ↦ f ω t)) :
    let g := fun ω (x : ℝ) ↦ f ω (max x 0)
    let Y := fun ω ↦ MassCoordinates.transform (followTotal (S ω) (g ω)) (g ω) (inverseClock (g ω))
    ∃ M : ℝ → ℝ → Ω → ℝ, IsProjectedDriver P W M g ∧ IsDriver P true M ∧
      IsFlow P true killed d e M Y ∧
      IndepFun (fun ω (p : ℝ≥0 × Icc (0 : ℝ) 1) ↦ M p.1 p.2 ω) (fun ω (r : ℝ≥0) ↦ f ω r) P ∧
      IndepFun (fun ω ↦ obs (Y ω)) (fun ω (r : ℝ≥0) ↦ f ω r) P ∧
      ∀ s ≥ 0, ∀ v ∈ Icc 0 1, ∀ X : ℝ → Ω → ℝ, Compatible P s M X →
        IsLine P true killed d e s v M X → ∀ᵐ ω ∂P, ∀ t ≥ s, X t ω = Y ω s t v

/-- A single two-sided standard Brownian motion on a probability space supplies, for each
pair of real dimensions and each admissible zero-boundary convention (dimension below two for
a killed flow, positive for a non-killed one), a positive-time Jacobi flow and its common
projected noise. The whole observed flow is almost surely a measurable function of that same
Brownian path; no additional independent random input is needed for different parameters.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, introduction, Theorem I and Theorem 4.6. -/
theorem_wanted jacobiFlows_from_one_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) (hB : twoSidedBrownian P B) :
    ∀ (d e : ℝ) (k : Bool), (if k then d < 2 else 0 < d) →
    ∃ (M : ℝ → ℝ → Ω → ℝ) (Y : Ω → ℝ → ℝ → ℝ → ℝ), IsDriver P true M ∧
      IsFlow P true k d e M Y ∧ ∃ F : (ℝ → ℝ) → _, Measurable F ∧
        ∀ᵐ ω ∂P, obs (Y ω) = F (B ω)

/-- For positive `μ,b`, on a probability space with two-sided standard Brownian motion, the
normalized local-time flow of `|B|-μL` stopped at local mass `b` has a forward non-killed
Jacobi `(2/μ,0)` flow on the positive half-axis and a backward killed Jacobi `(2-2/μ,0)`
flow read in the opposite direction on the negative half-axis. They are restrictions of the
same flow, not independent samples of the two laws.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Corollary 4.7 and Remark 4.8. -/
theorem_wanted localJacobiFlow_half_axes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) (hB : twoSidedBrownian P B)
    (μ b : ℝ) (hμ : 0 < μ) (hb : 0 < b) :
    let Y := fun ω ↦ fromBrownian μ b (B ω)
    ∃ M N : ℝ → ℝ → Ω → ℝ, IsDriver P true M ∧ IsDriver P true N ∧
      IsFlow P true false (2 / μ) 0 M Y ∧
      IsFlow P true true (2 - 2 / μ) 0 N (fun ω r x v ↦ Y ω (-r) (-x) v)

/-- On a standard Borel probability space carrying a two-sided standard Brownian motion, take
`μ,b>0`, `δ=2/μ`, and the normalized local-time flow from Remark 4.8. The threshold of the
backward lines that reach one admits a measurable version with initial law `Beta(δ/2,1)`.
Given that initial value, its negative-time and positive-time paths are independent. Started
at the shared value they solve the Jacobi martingale problems `(δ,2)` and `(δ,0)`, respectively.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Lemma 5.2 and Proposition 5.10. -/
theorem_wanted primitiveEve_law {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) (hB : twoSidedBrownian P B)
    (μ b : ℝ) (hμ : 0 < μ) (hb : 0 < b) :
    let d := 2 / μ
    ∃ (E : ℝ → Ω → ℝ) (hE : ∀ r, Measurable (E r)),
      (∀ᵐ ω ∂P, ∀ r, E r ω = eve (fromBrownian μ b (B ω)) r) ∧
      HasLaw (E 0) (betaMeasure (d / 2) 1) P ∧
      CondIndepFun (MeasurableSpace.comap (E 0) inferInstance) (hE 0).comap_le
        (fun ω (t : ℝ≥0) ↦ E (-t : ℝ) ω) (fun ω (t : ℝ≥0) ↦ E t ω) P ∧
      IsJacobiProcess P d 2 (fun t ↦ E (-t : ℝ)) ∧ IsJacobiProcess P d 0 (fun t ↦ E t)

end JacobiFlow
