/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.MaxwellHomogeneousLinearMedium
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for Maxwell equations in homogeneous linear media

These corollaries use the unit spatial ball and the time interval `(-1, 1)`,
with permittivity `2` and permeability `3`.

## Main results

- `MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium.constitutive_obstruction`
  excludes a Maxwell solution when the constitutive electric divergence is nonzero.
- `MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium.solution_from_constitutive_fields`
  reconstructs a Maxwell solution from the four macroscopic equations.
- `MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium.source_free_from_initial_constraints`
  obtains all four field equations from the curl equations and initial constraints
  in a conducting medium.
- `MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium.lossy_divergence_rate`
  obtains the electric divergence decay rate with conductivity `1`.
- `MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium.insulating_divergence_rate`
  checks the two conservation equations with conductivity `0`.
-/

open Set
open WantedExt.Physics.MaxwellHomogeneousLinearMedium

namespace MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium

private theorem source_free_from_initial_constraints
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 2 E (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hH : ContDiffOn ℝ 2 H (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hcE : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => E (y, t)) x = (-3 : ℝ) • deriv (fun τ => H (x, τ)) t)
    (hcH : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => H (y, t)) x =
        (1 : ℝ) • E (x, t) + (2 : ℝ) • deriv (fun τ => E (x, τ)) t)
    (hzero : ∀ x ∈ Metric.ball (0 : Space 3) 1,
      Space.div (fun y => E (y, 0)) x = 0 ∧ Space.div (fun y => H (y, 0)) x = 0) :
    ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.div (fun y => E (y, t)) x = 0 ∧
      Space.div (fun y => H (y, t)) x = 0 ∧
      Space.curl (fun y => E (y, t)) x =
        (-3 : ℝ) • deriv (fun τ => H (x, τ)) t ∧
      Space.curl (fun y => H (y, t)) x =
        E (x, t) + (2 : ℝ) • deriv (fun τ => E (x, τ)) t := by
  have h := maxwellHomogeneousLinearMedium (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball isOpen_Ioo
    ordConnected_Ioo (hE.of_le (by norm_num)) (hH.of_le (by norm_num))
  have hp := (h.2 hE hH hcE hcH).2.2
  intro x hx t ht
  obtain ⟨hEx, hHx⟩ := hp x hx 0 (by norm_num) (hzero x hx).1 (hzero x hx).2 t ht
  simpa only [one_smul] using And.intro hEx (And.intro hHx (And.intro
    (hcE x hx t ht) (hcH x hx t ht)))

private theorem constitutive_obstruction
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 1 E (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hH : ContDiffOn ℝ 1 H (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (x : Space 3) (hx : x ∈ Metric.ball 0 1) (t : ℝ) (ht : t ∈ Ioo (-1) 1)
    (hD : Space.div (fun y => (2 : ℝ) • E (y, t)) x ≠ 0) :
    ¬solvesMaxwell (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H := by
  intro hs
  have h := maxwellHomogeneousLinearMedium (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball isOpen_Ioo
    ordConnected_Ioo hE hH
  exact hD ((h.1.mp hs) x hx t ht).1

private theorem solution_from_constitutive_fields
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 1 E (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hH : ContDiffOn ℝ 1 H (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hD : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.div (fun y => (2 : ℝ) • E (y, t)) x = 0)
    (hB : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.div (fun y => (3 : ℝ) • H (y, t)) x = 0)
    (hcE : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => E (y, t)) x = -deriv (fun τ => (3 : ℝ) • H (x, τ)) t)
    (hcH : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => H (y, t)) x =
        E (x, t) + deriv (fun τ => (2 : ℝ) • E (x, τ)) t) :
    solvesMaxwell (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H := by
  have h := maxwellHomogeneousLinearMedium (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball isOpen_Ioo
    ordConnected_Ioo hE hH
  apply h.1.mpr
  intro x hx t ht
  simpa only [one_smul] using And.intro (hD x hx t ht) (And.intro (hB x hx t ht)
    (And.intro (hcE x hx t ht) (hcH x hx t ht)))

private theorem lossy_divergence_rate
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 2 E (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hH : ContDiffOn ℝ 2 H (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hcE : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => E (y, t)) x = (-3 : ℝ) • deriv (fun τ => H (x, τ)) t)
    (hcH : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => H (y, t)) x =
        (1 : ℝ) • E (x, t) + (2 : ℝ) • deriv (fun τ => E (x, τ)) t) :
    ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      deriv (fun τ => Space.div (fun y => E (y, τ)) x) t =
        -(1 / 2 : ℝ) * Space.div (fun y => E (y, t)) x ∧
      deriv (fun τ => Space.div (fun y => H (y, τ)) x) t = 0 := by
  have h := (maxwellHomogeneousLinearMedium (Metric.ball 0 1) (Ioo (-1) 1) 2 3 1 E H
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball isOpen_Ioo
    ordConnected_Ioo (hE.of_le (by norm_num)) (hH.of_le (by norm_num))).2 hE hH hcE hcH
  intro x hx t ht
  refine ⟨?_, h.1 x hx t ht⟩
  have he := h.2.1 x hx t ht
  nlinarith

private theorem insulating_divergence_rate
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 2 E (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hH : ContDiffOn ℝ 2 H (Metric.ball 0 1 ×ˢ Ioo (-1) 1))
    (hcE : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => E (y, t)) x = (-3 : ℝ) • deriv (fun τ => H (x, τ)) t)
    (hcH : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => H (y, t)) x = (2 : ℝ) • deriv (fun τ => E (x, τ)) t) :
    ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      deriv (fun τ => Space.div (fun y => E (y, τ)) x) t = 0 ∧
      deriv (fun τ => Space.div (fun y => H (y, τ)) x) t = 0 := by
  have hcH' : ∀ x ∈ Metric.ball (0 : Space 3) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      Space.curl (fun y => H (y, t)) x =
        (0 : ℝ) • E (x, t) + (2 : ℝ) • deriv (fun τ => E (x, τ)) t := by
    simpa only [zero_smul, zero_add] using hcH
  have h := (maxwellHomogeneousLinearMedium (Metric.ball 0 1) (Ioo (-1) 1) 2 3 0 E H
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball isOpen_Ioo
    ordConnected_Ioo (hE.of_le (by norm_num)) (hH.of_le (by norm_num))).2 hE hH hcE hcH'
  intro x hx t ht
  refine ⟨?_, h.1 x hx t ht⟩
  have he := h.2.1 x hx t ht
  nlinarith

end MathlibExtTest.Physics.MaxwellHomogeneousLinearMedium
