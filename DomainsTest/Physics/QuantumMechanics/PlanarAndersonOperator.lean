/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.QuantumMechanics.PlanarAndersonOperator
import Mathlib.Tactic.NormNum

/-! Regression checks for the disorder law and the response to a unit vector at the origin. -/

namespace DomainsTest.Physics.QuantumMechanics.PlanarAndersonOperator

open MeasureTheory Domains.Physics.QuantumMechanics.PlanarAndersonOperator
open scoped InnerProductSpace lp

private abbrev Site := ℤ × ℤ
private noncomputable abbrev Wavefunction := ℓ²(Site, ℂ)
private noncomputable def delta (x : Site) : Wavefunction := lp.single 2 x (1 : ℂ)

-- Compute the stencil on a unit vector without using the existence theorem.
private theorem origin_response (v : Site → ℝ) (H : Wavefunction →L[ℂ] Wavefunction)
    (hH : ∀ (u : Wavefunction) (x : Site),
      (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
        u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x) :
    (H (delta (0, 0))) (0, 0) = (v (0, 0) : ℂ) ∧
    (H (delta (0, 0))) (1, 0) = 1 ∧ (H (delta (0, 0))) (-1, 0) = 1 ∧
    (H (delta (0, 0))) (0, 1) = 1 ∧ (H (delta (0, 0))) (0, -1) = 1 ∧
    (H (delta (0, 0))) (1, 1) = 0 := by
  norm_num [hH, delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]

-- The matrix entries for the bond from the origin to its right neighbor are conjugates.
example (v : Site → ℝ) (H : Wavefunction →L[ℂ] Wavefunction)
    (hH : ∀ (u : Wavefunction) (x : Site),
      (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
        u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x) :
    ⟪H (delta (0, 0)), delta (1, 0)⟫_ℂ = ⟪delta (0, 0), H (delta (1, 0))⟫_ℂ := by
  rw [delta, delta, lp.inner_single_right, lp.inner_single_left]
  have hright : (H (lp.single 2 (0, 0) (1 : ℂ))) (1, 0) = 1 :=
    (origin_response v H hH).2.1
  rw [hright, hH (lp.single 2 (1, 0) (1 : ℂ)) (0, 0)]
  norm_num [lp.single_apply, Pi.single_apply, Prod.mk.injEq]

-- Check that the almost-sure claim at h = 1 is with respect to a probability law.
example : (Measure.infinitePi (fun _ : Site =>
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))) Set.univ = 1 := by
  let := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (μ := (volume : Measure ℝ)) (s := Set.Icc (-1) 1)
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact measure_univ

-- At h = 1 the public theorem supplies a self-adjoint operator with the expected response.
example : ∀ᵐ v ∂Measure.infinitePi (fun _ : Site =>
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)),
    ∃ H : Wavefunction →L[ℂ] Wavefunction, IsSelfAdjoint H ∧
      (H (delta (0, 0))) (0, 0) = (v (0, 0) : ℂ) ∧
      (H (delta (0, 0))) (1, 0) = 1 ∧ (H (delta (0, 0))) (-1, 0) = 1 ∧
      (H (delta (0, 0))) (0, 1) = 1 ∧ (H (delta (0, 0))) (0, -1) = 1 ∧
      (H (delta (0, 0))) (1, 1) = 0 := by
  filter_upwards [anderson_operator_exists_ae (h := 1) (by norm_num)] with v hv
  obtain ⟨H, hself, hH⟩ := hv
  exact ⟨H, hself, origin_response v H hH⟩

end DomainsTest.Physics.QuantumMechanics.PlanarAndersonOperator
