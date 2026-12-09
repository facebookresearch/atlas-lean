/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination


/-!
# Spatial support of an observation

`IsObservationSupport` specifies domain sites with nonnegative fractions summing to one.
`supportedValue` evaluates the center of mass of their field values at each outcome.
`spatialSupport` identifies this value with the weighted sum, recovers a single site with
fraction one, and gives arithmetic averages for nonempty equal-volume families and volume
averages for nonnegative volumes with positive total volume.

Sources: [*Choosing the Discretization Level for Block Property Estimation*][discretization],
sections "Discretization" and "Composite Size"; D. G. Rossiter,
[*An introduction to applied geostatistics*, Lecture 5][rossiter], sections "Topic: Block
Kriging" and "Integration of semivariances for block kriging".

[discretization]: https://geostatisticslessons.com/lessons/discretization
[rossiter]: https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf
-/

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
public theorem spatialSupport {S Ω : Type*} (D : Set S) (Z : S → Ω → ℝ) :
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
    := by
  have general : ∀ (m : ℕ) (s : Fin m → S) (a : Fin m → ℝ),
      IsObservationSupport D s a →
        supportedValue s a Z = fun ω => ∑ j, a j * Z (s j) ω := by
    intro m s a hsupport
    unfold IsObservationSupport at hsupport
    funext ω
    simp only [supportedValue]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsupport.2.2]
    simp only [smul_eq_mul]
  refine ⟨general, ?_, ?_, ?_⟩
  · intro s hs
    have hsupp : IsObservationSupport D (fun _ : Fin 1 => s) (fun _ => 1) :=
      ⟨fun _ => hs, fun _ => zero_le_one, by simp⟩
    refine ⟨hsupp, ?_⟩
    rw [general 1 (fun _ : Fin 1 => s) (fun _ => 1) hsupp]
    funext ω
    simp
  · intro m hm s hs
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hsum : ∑ _j : Fin m, (1 / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hm0]
    have hsupp : IsObservationSupport D s (fun _ => 1 / (m : ℝ)) :=
      ⟨hs, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg m), hsum⟩
    refine ⟨hsupp, ?_⟩
    rw [general m s (fun _ => 1 / (m : ℝ)) hsupp]
    funext ω
    rw [← Finset.mul_sum, mul_comm (1 / (m : ℝ)) _, mul_one_div]
  · intro m s v hs hv hV
    have hV0 : (∑ j, v j) ≠ 0 := ne_of_gt hV
    have hsum : ∑ j, v j / ∑ k, v k = 1 := by
      rw [← Finset.sum_div, div_self hV0]
    have hsupp : IsObservationSupport D s (fun j => v j / ∑ k, v k) :=
      ⟨hs, fun j => div_nonneg (hv j) (le_of_lt hV), hsum⟩
    refine ⟨hsupp, ?_⟩
    rw [general m s (fun j => v j / ∑ k, v k) hsupp]
    funext ω
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]

end WantedExt.EarthScience.SpatialSupport
