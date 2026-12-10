/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Van Hove convergence of bounded domains -/

@[expose] public section

open Filter MeasureTheory

namespace WantedExt.StatisticalMechanics

/-- The half-open cube `C_a(k)` is the set of points `x` satisfying
`a * kᵢ ≤ xᵢ < a * kᵢ + a` for every coordinate `i`. -/
def halfOpenCube (d : ℕ) (a : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a * (k i : ℝ) ≤ x i ∧ x i < a * (k i : ℝ) + a}

/-- `N_a⁻(Λ)` counts the indices `k` for which `C_a(k) ⊆ Λ`, returning `0` if there
are infinitely many. -/
noncomputable def innerCubeCount (d : ℕ) (a : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ}.ncard

/-- `N_a⁺(Λ)` counts the indices `k` for which `C_a(k)` meets the closure of `Λ`,
returning `0` if there are infinitely many. -/
noncomputable def outerCubeCount (d : ℕ) (a : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty}.ncard

/-- `∂_r Λ` is the set of points whose extended distance to the frontier of `Λ`
is at most `ENNReal.ofReal r` (negative radii are read as zero). -/
noncomputable def boundaryCollar (d : ℕ) (r : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.cthickening r (frontier Λ)

/-- A sequence `(Λ_n)` of sets in `ℝ^d` converges to infinity in the sense of Van Hove
if every `Λ_n` is bounded and Lebesgue-measurable (`NullMeasurableSet` with respect
to `volume`) with positive volume, the volume `∣Λ_n∣` diverges to `+∞`, and for every
cube side length `a > 0` the relative volume
`a^d * (N_a⁺(Λ_n) - N_a⁻(Λ_n)) / ∣Λ_n∣` of the boundary layer of cubes tends to `0`.
The difference of counts is natural-number subtraction. -/
noncomputable def vanHoveConvergence (d : ℕ)
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ n, Bornology.IsBounded (Λ n)) ∧
    (∀ n, NullMeasurableSet (Λ n) volume) ∧
    (∀ n, 0 < volume (Λ n)) ∧
    Tendsto (fun n => volume (Λ n)) atTop (nhds (⊤ : ENNReal)) ∧
    ∀ a : ℝ, 0 < a →
      Tendsto (fun n =>
        a ^ d * ((outerCubeCount d a (Λ n) - innerCubeCount d a (Λ n) : ℕ) : ℝ) /
          (volume (Λ n)).toReal) atTop (nhds 0)

/-- The volumes `volume (Λ n)` tend to `+∞`, and for every `r > 0` the real ratios
`(volume (boundaryCollar d r (Λ n))).toReal / (volume (Λ n)).toReal` tend to `0`.
An infinite volume is converted to `0`, and real division by `0` gives `0`. -/
noncomputable def vanHoveCollarCriterion (d : ℕ)
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Tendsto (fun n => volume (Λ n)) atTop (nhds (⊤ : ENNReal)) ∧
    ∀ r : ℝ, 0 < r →
      Tendsto (fun n =>
        (volume (boundaryCollar d r (Λ n))).toReal / (volume (Λ n)).toReal)
        atTop (nhds 0)

/-- Van Hove convergence of bounded domains, equivalently via boundary collars.
For `d ≥ 1` and a sequence of bounded Lebesgue-measurable sets of positive volume
in `ℝ^d` (Lebesgue-measurable as `NullMeasurableSet` with respect to `volume`),
convergence to infinity in the sense of Van Hove — diverging volume with vanishing
relative boundary layer for every cube side `a > 0` — holds if and only if the volume
diverges and the relative volume of every fixed-width collar `∂_r Λ_n` vanishes.
Sequences are indexed from `0`; the limits are unaffected. Volumes in ratios are
real-valued via `ENNReal.toReal`.

Sources: D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969,
Chapter 2, Definition 2.1.1, https://doi.org/10.1142/4090; M. E. Fisher, "The free
energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17
(1964), 377–410, §2, https://doi.org/10.1007/BF00250473. -/
public theorem_wanted vanHove_convergence_equivalence
    (d : ℕ) [NeZero d] (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hbound : ∀ n, Bornology.IsBounded (Λ n))
    (hmeas : ∀ n, NullMeasurableSet (Λ n) volume)
    (hpos : ∀ n, 0 < volume (Λ n)) :
    vanHoveConvergence d Λ ↔ vanHoveCollarCriterion d Λ

end WantedExt.StatisticalMechanics
