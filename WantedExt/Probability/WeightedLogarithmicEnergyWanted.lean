/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Probability.LogarithmicPotentialWanted
public import WantedExt.Probability.BenArousGuionnetWanted
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Defs

open MeasureTheory Filter
open scoped ENNReal Topology

namespace WantedExt.Probability.WeightedLogarithmicEnergy

public noncomputable def extendedIntegral {α : Type*} [MeasurableSpace α]
    (f : α → EReal) (μ : Measure α) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ) : EReal)

public noncomputable def logarithmicEnergy (μ : Measure ℂ) : EReal :=
  extendedIntegral
    (WantedExt.Probability.LogarithmicPotential.logarithmicPotential μ) μ

public def HasPositiveLogarithmicCapacity (S : Set ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S ∧
    ∃ μ : ProbabilityMeasure ℂ, (μ : Measure ℂ) K = 1 ∧
      ⊥ < logarithmicEnergy (μ : Measure ℂ) ∧ logarithmicEnergy (μ : Measure ℂ) < ⊤

public def IsAdmissibleExternalField (S : Set ℂ) (V : S → EReal) : Prop :=
  (∀ x, V x ≠ ⊥) ∧ LowerSemicontinuous V ∧
    HasPositiveLogarithmicCapacity (Subtype.val '' {x : S | V x < ⊤}) ∧
    (¬ Bornology.IsBounded S →
      Tendsto (fun x : S => V x - ((2 * Real.log ‖(x : ℂ)‖ : ℝ) : EReal))
        (comap (fun x : S => ‖(x : ℂ)‖) atTop) (𝓝 (⊤ : EReal)))

public noncomputable def logarithmicKernel (x y : ℂ) : EReal :=
  -ENNReal.log (ENNReal.ofReal ‖x - y‖)

public noncomputable def weightedLogarithmicKernel (S : Set ℂ) (V : S → EReal)
    (x y : S) : EReal :=
  logarithmicKernel (x : ℂ) (y : ℂ) +
    ((1 / 2 : ℝ) : EReal) * (V x + V y)

/-- An equilibrium measure for a weighted energy functional is a Borel probability
measure attaining its infimum over all Borel probabilities on `S`. -/
public def IsEquilibriumMeasure (S : Set ℂ) (I : ProbabilityMeasure S → EReal)
    (μ : ProbabilityMeasure S) : Prop :=
  I μ = ⨅ ν : ProbabilityMeasure S, I ν

/-- **Weighted logarithmic energy** on a closed set `S ⊆ ℂ` of positive logarithmic
capacity with an admissible external field `V : S → (-∞, +∞]`.
The returned functional is defined on every Borel probability on `S` by
`I_V(μ) = ∫∫ (log |x - y|⁻¹ + (V(x) + V(y))/2) dμ(x) dμ(y)`.
Its type records a real lower bound for the symmetrized kernel, finiteness of its
negative-part integral, and values in `(-∞, +∞]`. The positive-part-minus-negative-part
formula is therefore unambiguous and agrees with the shifted nonnegative integral.
When `∫ V dμ < +∞`, it equals `∫ Uμ dμ + ∫ V dμ`, where `Uμ` is the existing
logarithmic potential of the pushforward to `ℂ`; `∫ Uμ dμ` equals the double
logarithmic integral. The logarithmic kernel is `+∞` on the diagonal.

Positive logarithmic capacity is expressed by the compact finite-energy probability
criterion. Admissibility means lower semicontinuity, exclusion of `-∞`, positive
capacity of the finite locus, and `V(x) - 2 log |x| → +∞` at norm infinity when `S`
is unbounded. For the returned functional `I`, `IsEquilibriumMeasure S I μ` defines
an equilibrium measure by attainment of the infimum. No existence or uniqueness
of an equilibrium measure is asserted.

Sources: E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Springer
(1997), Chapter I, §I.1, Definition 1.1 and equation (1.4), with `Q = V/2`,
https://doi.org/10.1007/978-3-662-03329-6; S. Serfaty, *Coulomb Gases and Ginzburg–Landau
Vortices*, EMS (2015), Chapter 2, §2.1, https://doi.org/10.4171/152. -/
public def_wanted weightedLogarithmicEnergy (S : Set ℂ)
    (hS : IsClosed S) (hcap : HasPositiveLogarithmicCapacity S) (V : S → EReal)
    (hV : IsAdmissibleExternalField S V) :
    { I : ProbabilityMeasure S → EReal //
      ∃ c : ℝ, (∀ x y : S, (c : EReal) ≤ weightedLogarithmicKernel S V x y) ∧
        ∀ μ : ProbabilityMeasure S,
          I μ = extendedIntegral
            (fun p : S × S => weightedLogarithmicKernel S V p.1 p.2)
            ((μ : Measure S).prod (μ : Measure S)) ∧
          (∫⁻ p : S × S, (-weightedLogarithmicKernel S V p.1 p.2).toENNReal
            ∂((μ : Measure S).prod (μ : Measure S))) < ⊤ ∧
          I μ ≠ ⊥ ∧
          I μ =
            ((∫⁻ p : S × S,
              (weightedLogarithmicKernel S V p.1 p.2 - (c : EReal)).toENNReal
              ∂((μ : Measure S).prod (μ : Measure S))) : EReal) + (c : EReal) ∧
          (extendedIntegral V (μ : Measure S) < ⊤ →
            logarithmicEnergy ((μ : Measure S).map Subtype.val) =
              extendedIntegral (fun p : S × S => logarithmicKernel (p.1 : ℂ) (p.2 : ℂ))
                ((μ : Measure S).prod (μ : Measure S)) ∧
            I μ = logarithmicEnergy ((μ : Measure S).map Subtype.val) +
              extendedIntegral V (μ : Measure S)) }

end WantedExt.Probability.WeightedLogarithmicEnergy
