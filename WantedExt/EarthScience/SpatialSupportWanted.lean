/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace WantedExt.EarthScience.SpatialSupport

/-- Finite support consists of domain sites and nonnegative fractions summing to one. -/
public def IsObservationSupport {S : Type*} {m : ℕ} (D : Set S)
    (s : Fin m → S) (a : Fin m → ℝ) : Prop :=
  (∀ j, s j ∈ D) ∧ (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1

/-- The center of mass of field values at fixed support sites, evaluated at each outcome. -/
public noncomputable def supportedValue {S Ω : Type*} {m : ℕ}
    (s : Fin m → S) (a : Fin m → ℝ) (Z : S → Ω → ℝ) : Ω → ℝ :=
  fun ω => Finset.univ.centerMass a (fun j => Z (s j) ω)

/-- For a quantity that averages linearly, a finite observation support gives the weighted sum
of field values. A single site with fraction one recovers a point observation. Equal-volume
pieces use equal fractions; a volume average of unequal-volume pieces uses their volume
fractions. The equal-volume case requires a nonempty family, and the volume-fraction case
requires nonnegative volumes with positive total volume.

Sites and fractions are fixed independently of the outcome: they describe the material
measured, rather than prediction weights to be chosen later. All displayed equalities hold as
functions of outcomes. The source's "Discretization" section averages an evenly spaced
`n × n` grid with weight `1/n²` at every node; the theorem allows any finite normalized
nonnegative weights.

Sources: [*Choosing the Discretization Level for Block Property Estimation*][discretization],
sections "Discretization" and "Composite Size"; D. G. Rossiter,
[*An introduction to applied geostatistics*, Lecture 5][rossiter], sections "Topic: Block
Kriging" and "Integration of semivariances for block kriging".

[discretization]: https://geostatisticslessons.com/lessons/discretization
[rossiter]: https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf -/
public theorem_wanted spatialSupport {S Ω : Type*} (D : Set S) (Z : S → Ω → ℝ) :
    (∀ (m : ℕ) (s : Fin m → S) (a : Fin m → ℝ)
      (hsupport : IsObservationSupport D s a),
        supportedValue s a Z = fun ω => ∑ j, a j * Z (s j) ω) ∧
    (∀ (s : S) (hs : s ∈ D),
      IsObservationSupport D (fun _ : Fin 1 => s) (fun _ => 1) ∧
        supportedValue (fun _ : Fin 1 => s) (fun _ => 1) Z = Z s) ∧
    (∀ (m : ℕ) (hm : 0 < m) (s : Fin m → S) (hs : ∀ j, s j ∈ D),
      IsObservationSupport D s (fun _ => 1 / (m : ℝ)) ∧
        supportedValue s (fun _ => 1 / (m : ℝ)) Z =
          fun ω => (∑ j, Z (s j) ω) / (m : ℝ)) ∧
    (∀ (m : ℕ) (s : Fin m → S) (v : Fin m → ℝ)
      (hs : ∀ j, s j ∈ D) (hv : ∀ j, 0 ≤ v j) (hV : 0 < ∑ j, v j),
      IsObservationSupport D s (fun j => v j / ∑ k, v k) ∧
        supportedValue s (fun j => v j / ∑ k, v k) Z =
          fun ω => (∑ j, v j * Z (s j) ω) / ∑ j, v j)

end WantedExt.EarthScience.SpatialSupport
