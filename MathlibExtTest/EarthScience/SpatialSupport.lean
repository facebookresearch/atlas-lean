/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.EarthScience.SpatialSupport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Combination

/-!
# Spatial support tests

Each case of `spatialSupport` is exercised on the field `s * ω + s ^ 2` over `[1, 3]`.
The two-site cases use distinct sites, with equal fractions or positive unequal volumes.

Sources: [*Choosing the Discretization Level for Block Property Estimation*][discretization],
sections "Discretization" and "Composite Size"; D. G. Rossiter,
[*An introduction to applied geostatistics*, Lecture 5][rossiter], sections "Topic: Block
Kriging" and "Integration of semivariances for block kriging".

[discretization]: https://geostatisticslessons.com/lessons/discretization
[rossiter]: https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf
-/

open scoped BigOperators

namespace MathlibExtTest.EarthScience.SpatialSupport

open WantedExt.EarthScience.SpatialSupport

private def sites : Fin 2 → ℝ := ![1, 3]

private def field (s ω : ℝ) : ℝ := s * ω + s ^ 2

example : supportedValue sites (fun j => (![1, 3] : Fin 2 → ℝ) j / 4) field =
    fun ω => (5 / 2 : ℝ) * ω + 7 := by
  have hsites : ∀ j, sites j ∈ Set.Icc (1 : ℝ) 3 := by
    norm_num [Fin.forall_fin_two, sites]
  have hvolumes : ∀ j, 0 ≤ (![1, 3] : Fin 2 → ℝ) j := by
    norm_num [Fin.forall_fin_two]
  have htotal : 0 < ∑ j, (![1, 3] : Fin 2 → ℝ) j := by
    norm_num [Fin.sum_univ_two]
  have hsupp := ((spatialSupport (Set.Icc (1 : ℝ) 3) field).2.2.2
    2 sites ![1, 3] hsites hvolumes htotal).1
  have h := (spatialSupport (Set.Icc (1 : ℝ) 3) field).1
    2 sites (fun j => (![1, 3] : Fin 2 → ℝ) j / ∑ k, (![1, 3] : Fin 2 → ℝ) k) hsupp
  norm_num [Fin.sum_univ_two] at h
  rw [h]
  funext ω
  norm_num [Fin.sum_univ_two, sites, field]
  ring

example : IsObservationSupport (Set.Icc (1 : ℝ) 3)
    (fun _ : Fin 1 => 3) (fun _ => 1) ∧
    supportedValue (fun _ : Fin 1 => 3) (fun _ => 1) field = fun ω => 3 * ω + 9 := by
  obtain ⟨hsupp, h⟩ := (spatialSupport (Set.Icc (1 : ℝ) 3) field).2.1 3 (by norm_num)
  refine ⟨hsupp, h.trans ?_⟩
  funext ω
  norm_num [field]

example : IsObservationSupport (Set.Icc (1 : ℝ) 3) sites (fun _ => 1 / 2) ∧
    supportedValue sites (fun _ => 1 / 2) field = fun ω => 2 * ω + 5 := by
  have hsites : ∀ j, sites j ∈ Set.Icc (1 : ℝ) 3 := by
    norm_num [Fin.forall_fin_two, sites]
  obtain ⟨hsupp, h⟩ := (spatialSupport (Set.Icc (1 : ℝ) 3) field).2.2.1
    2 (by norm_num) sites hsites
  norm_num at hsupp h
  refine ⟨hsupp, ?_⟩
  rw [h]
  funext ω
  norm_num [Fin.sum_univ_two, sites, field]
  ring

example : IsObservationSupport (Set.Icc (1 : ℝ) 3) sites
    (fun j => (![1, 3] : Fin 2 → ℝ) j / 4) ∧
    supportedValue sites (fun j => (![1, 3] : Fin 2 → ℝ) j / 4) field =
      fun ω => (5 / 2 : ℝ) * ω + 7 := by
  have hsites : ∀ j, sites j ∈ Set.Icc (1 : ℝ) 3 := by
    norm_num [Fin.forall_fin_two, sites]
  have hvolumes : ∀ j, 0 ≤ (![1, 3] : Fin 2 → ℝ) j := by
    norm_num [Fin.forall_fin_two]
  have htotal : 0 < ∑ j, (![1, 3] : Fin 2 → ℝ) j := by
    norm_num [Fin.sum_univ_two]
  obtain ⟨hsupp, h⟩ := (spatialSupport (Set.Icc (1 : ℝ) 3) field).2.2.2
    2 sites ![1, 3] hsites hvolumes htotal
  norm_num [Fin.sum_univ_two] at hsupp h
  refine ⟨hsupp, ?_⟩
  rw [h]
  funext ω
  norm_num [Fin.sum_univ_two, sites, field]
  ring

end MathlibExtTest.EarthScience.SpatialSupport
