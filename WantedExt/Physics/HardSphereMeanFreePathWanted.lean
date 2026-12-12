/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibExt.Chemistry.KineticTheory

/-! # Mean free path of hard-sphere molecules -/

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory Real

/-- Mean free path of hard spheres of diameter `d > 0` at number density `n > 0`, with collision
cross-section `σ = π d²`.

*Collision law.* Let the target centres be a random set `X ω ⊆ ℝ³` on a probability space
`(Ω, P)` forming a Poisson point process of intensity `n`: for every bounded Borel set `S` the
number of centres in `S` is Poisson with mean `n · vol S`, and the numbers of centres in finitely
many pairwise disjoint bounded Borel sets are independent. A test particle starts at the origin
and moves along the unit vector `u`; it collides with the first target whose centre comes within
distance `d` of its path. Condition on the event `E` that no centre lies within distance `d` of the
starting point. Then, for every `x ≥ 0`, the conditional probability that no centre lies within
distance `d` of the path segment of length `x` is `e^{-nσx}`, and the free distance
`D = sup {x ≥ 0 | no centre within distance d of the segment of length x}` has conditional mean
`1 / (nσ)`.

*Maxwell–Boltzmann gas.* For `R, T, M > 0`, let `f` be the three-dimensional Maxwell–Boltzmann
velocity density `f(v) = (M / (2πRT))^{3/2} e^{-M|v|² / (2RT)}`. Its mean speed `∫ |v| f(v) dv` is
the mean speed `v̄ = Chemistry.KineticTheory.meanSpeed R T M`; the mean relative speed
`∫∫ |v - w| f(v) f(w) dv dw` of two independent molecules is `√2 v̄`. With the collision rate per
molecule `ν = nσ · √2 v̄`, the mean free path is `ℓ = v̄ / ν = 1 / (√2 nσ)`.

Here `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; "within distance `d`" is the closed
`d`-thickening (`Metric.cthickening`), the segment is `segment ℝ 0 (x • u)`, counts of centres are
`Set.ncard` (which is `0` for an infinite set), the Poisson law with mean `r` is
`ProbabilityTheory.poissonMeasure r`, and `P[|E]` is `P` conditioned on `E`. The velocity
density is parametrized, as `meanSpeed` is, by the gas constant `R` and the molar mass `M`; with
`R / M = k_B / m` it is the density in terms of `k_B T / m`, and `v̄ = √(8 k_B T / (π m))`.

Source: J. Tatum, *Heat and Thermodynamics*, §6.6, "Collisions",
[LibreTexts](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Heat_and_Thermodynamics_(Tatum)/06%3A_Properties_of_Gases/6.06%3A_Collisions):
in its opening paragraphs, two equal hard spheres collide when their centres are a diameter `d`
apart, so the collision cross-section has area `πd²`, and a molecule of speed `c` sweeps out a
cylinder of volume `σct` in time `t`; in its paragraph on the Maxwell–Boltzmann distribution, the
author reports, as a claim he has not checked himself, that the mean relative speed is `√2 c̄`
with `c̄ = √(8kT/(πm))`, which gives `τ = 1/(√2 σ c̄ n)` and `λ = 1/(√2 σ n)`. The source does not
prove the exponential law of the free distance, its conditioning on an empty starting ball, or the
value of the mean relative speed.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition, Basic Books (2010), Sections 43-1 and 43-2. -/
public theorem_wanted hardSphere_meanFreePath (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ S : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet S → Bornology.IsBounded S →
        HasLaw (fun ω => (X ω ∩ S).ncard)
          (poissonMeasure (Real.toNNReal (n * volume.real S))) P) →
      (∀ (k : ℕ) (S : Fin k → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, MeasurableSet (S i)) → (∀ i, Bornology.IsBounded (S i)) →
        Pairwise (Function.onFun Disjoint S) →
        iIndepFun (fun i ω => (X ω ∩ S i).ncard) P) →
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      let ball : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 d
      let tube : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun x =>
        Metric.cthickening d (segment ℝ 0 (x • u))
      let E : Set Ω := {ω | X ω ∩ ball = ∅}
      let D : Ω → ℝ := fun ω => sSup {x : ℝ | 0 ≤ x ∧ X ω ∩ tube x = ∅}
      (∀ x : ℝ, 0 ≤ x →
        P[|E] {ω | X ω ∩ tube x = ∅} = ENNReal.ofReal (exp (-(n * (π * d ^ 2) * x)))) ∧
      ∫ ω, D ω ∂(P[|E]) = 1 / (n * (π * d ^ 2))) ∧
    ∀ R T M : ℝ, 0 < R → 0 < T → 0 < M →
      let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun v =>
        (M / (2 * π * R * T)) ^ ((3 : ℝ) / 2) * exp (-(M * ‖v‖ ^ 2) / (2 * R * T))
      let vbar := Chemistry.KineticTheory.meanSpeed R T M
      let ν := n * (π * d ^ 2) * (√2 * vbar)
      (∫ v, ‖v‖ * f v = vbar) ∧
      (∫ v, ∫ w, ‖v - w‖ * f v * f w = √2 * vbar) ∧
      vbar / ν = 1 / (√2 * n * (π * d ^ 2))

end WantedExt.Physics
