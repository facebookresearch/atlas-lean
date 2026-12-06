/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Pressure summary of finite velocity bins -/

namespace WantedExt.Physics

open MeasureTheory

/-- The atomic velocity measure with number-density weights, retaining list multiplicity; a
negative input weight contributes zero. -/
public noncomputable def finiteVelocityBinsMeasure
    (bins : List ((Fin 3 → ℝ) × ℝ)) : Measure (Fin 3 → ℝ) :=
  (bins.map fun b => ENNReal.ofReal b.2 • Measure.dirac b.1).sum

/-- The summary of a list of velocity bins `(v_a, w_a)` with real weights. With
`W = ∑ w_a` the total weight, the summary is `none`, with no mean, exactly when `W = 0`.
Otherwise it is `some (W, u, S)`, with the weighted mean `u = (∑ w_a v_a) / W` and the
unnormalized centered second moment `S i j = ∑ w_a (v_a i - u i) (v_a j - u j)`, not divided
by `W`. -/
public noncomputable def finiteVelocityBinsSummary
    (bins : List ((Fin 3 → ℝ) × ℝ)) :
    Option (ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) := by
  classical
  let W := (bins.map Prod.snd).sum
  exact if W = 0 then none else
    let u : Fin 3 → ℝ := fun i => (bins.map fun b => b.2 * b.1 i).sum / W
    let S : Fin 3 → Fin 3 → ℝ := fun i j =>
      (bins.map fun b => b.2 * (b.1 i - u i) * (b.1 j - u j)).sum
    some (W, u, S)

/-- Fix one position and time and a species mass `m > 0`. A finite list of velocity bins has
nonnegative real number-density weights, including any velocity-cell volume factor; a sample
of the distribution function at the bin center alone is not such a weight. Repeated velocities
are allowed, and real weights exclude infinite values.

The total density is `W`. Exactly when `W = 0`, the summary is empty and has no mean. When
`W > 0`, the summary is `(W, u, S)`, with the weighted mean `u` and the unnormalized centered
second moment `S`. There is no division of `S` by `W`, bin count, or a sample-size correction.
For the atomic measure `∑ a, w_a δ_{v_a}`, density is its zeroth moment, particle flux is `W u`,
and pressure is `m S`. A single positive bin has its bin velocity as mean and zero pressure.
These identities are exact for the atomic distribution; approximation of a continuous
distribution is a separate modeling choice.

Sources: P. Pébay, T. B. Terriberry, H. Kolla and J. Bennett, *Numerically stable, scalable formulas
for parallel and online computation of higher-order multivariate central moments with arbitrary
weights*, Computational Statistics 31 (2016), [open manuscript][pebay], Eq. (3.14), §3.3,
Eqs. (3.23)–(3.25); R. Fitzpatrick, *Plasma Physics*,
[Moments of Distribution Function][fitzpatrick], Eqs. (4.6), (4.11)–(4.12).

[pebay]: https://www.osti.gov/servlets/purl/1427275
[fitzpatrick]: https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html -/
public theorem_wanted finiteVelocityBins_pressure_summary (m : ℝ) (hm : 0 < m)
    (bins : List ((Fin 3 → ℝ) × ℝ)) (hw : ∀ b ∈ bins, 0 ≤ b.2) :
    let W : ℝ := (bins.map Prod.snd).sum
    let μ := finiteVelocityBinsMeasure bins
    (∫ v : Fin 3 → ℝ, (1 : ℝ) ∂μ) = W ∧
    (W = 0 ↔ finiteVelocityBinsSummary bins = none) ∧
    (0 < W → ∃ (u : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ),
      finiteVelocityBinsSummary bins = some (W, u, S) ∧
      (∀ i, u i = (bins.map fun b => b.2 * b.1 i).sum / W) ∧
      (∀ i j, S i j = (bins.map fun b => b.2 * (b.1 i - u i) * (b.1 j - u j)).sum) ∧
      (∀ i, (∫ v : Fin 3 → ℝ, v i ∂μ) = W * u i) ∧
      (∀ i j, (∫ v : Fin 3 → ℝ, (v i - u i) * (v j - u j) ∂μ) = S i j) ∧
      (∀ i j, m * (∫ v : Fin 3 → ℝ, (v i - u i) * (v j - u j) ∂μ) = m * S i j)) ∧
    (∀ (v : Fin 3 → ℝ) (w : ℝ), 0 < w →
      finiteVelocityBinsSummary [(v, w)] = some (w, v, 0) ∧
      ∀ i j, m * (∫ x : Fin 3 → ℝ, (x i - v i) * (x j - v j)
        ∂finiteVelocityBinsMeasure [(v, w)]) = 0)

end WantedExt.Physics
