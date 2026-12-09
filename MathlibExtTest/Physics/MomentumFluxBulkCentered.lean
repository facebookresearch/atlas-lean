/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.MomentumFluxBulkCentered
import Mathlib.Tactic.Ring

/-!
# Tests for bulk and centered momentum flux

## Main results

- `MathlibExtTest.Physics.MomentumFluxBulkCentered.trace_identity` derives the
  integrated trace decomposition and its integrability from the three diagonal entries.
- `MathlibExtTest.Physics.MomentumFluxBulkCentered.offDiagonal_positive` shows that
  positive first moments in coordinates `0` and `1`, with zero centered cross moment,
  give a positive off-diagonal momentum flux and an integrable raw cross moment.

Both results assume positive mass and number density and a measurable nonnegative density
with integrable zeroth and norm-squared-weighted moments.

Sources: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.9), (4.11)–(4.12)
and (4.17). His uppercase stress tensor is `T` here, and his centered pressure tensor is `P`.
-/

namespace MathlibExtTest.Physics.MomentumFluxBulkCentered

open MeasureTheory

/-- `MathlibExtTest.Physics.MomentumFluxBulkCentered.trace_identity` derives the
integrability and bulk-plus-centered trace formula for positive mass and number density,
assuming a measurable nonnegative density with integrable zeroth and second moments. -/
public theorem trace_identity
    (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hm : 0 < m) (hf : Measurable f) (hf_nonneg : ∀ v, 0 ≤ f v)
    (hf_integrable : Integrable f volume)
    (hf_second : Integrable (fun v => ‖v‖ ^ 2 * f v) volume)
    (hn_pos : 0 < ∫ v, f v) :
    let n : ℝ := ∫ v, f v
    let u : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i => (∫ v, v i * f v) / n)
    Integrable (fun v => ∑ i : Fin 3, v i * v i * f v) volume ∧
      m * (∫ v, ∑ i : Fin 3, v i * v i * f v) =
        m * n * (∑ i : Fin 3, (u i) ^ 2) +
          ∑ i : Fin 3, m * ∫ v, (v i - u i) * (v i - u i) * f v := by
  intro n u
  obtain ⟨hraw, hsplit⟩ := MathlibExt.Physics.momentum_flux_bulk_centered
    m f hm hf hf_nonneg hf_integrable hf_second hn_pos
  refine ⟨integrable_finsetSum _ (fun i _ => hraw i i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hraw i i), Finset.mul_sum]
  calc
    _ = ∑ i : Fin 3, (m * n * u i * u i +
        m * ∫ v, (v i - u i) * (v i - u i) * f v) :=
      Finset.sum_congr rfl (fun i _ => hsplit i i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- `MathlibExtTest.Physics.MomentumFluxBulkCentered.offDiagonal_positive` uses positive
mass, number density, and first moments in coordinates `0` and `1`, together with zero
centered cross moment, to obtain positive off-diagonal flux and raw-moment integrability.
The density is measurable and nonnegative with integrable zeroth and second moments. -/
public theorem offDiagonal_positive
    (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hm : 0 < m) (hf : Measurable f) (hf_nonneg : ∀ v, 0 ≤ f v)
    (hf_integrable : Integrable f volume)
    (hf_second : Integrable (fun v => ‖v‖ ^ 2 * f v) volume)
    (hn_pos : 0 < ∫ v, f v)
    (hflux0 : 0 < ∫ v, v 0 * f v) (hflux1 : 0 < ∫ v, v 1 * f v)
    (hcross : (∫ v, (v 0 - (∫ w, w 0 * f w) / (∫ w, f w)) *
      (v 1 - (∫ w, w 1 * f w) / (∫ w, f w)) * f v) = 0) :
    Integrable (fun v => v 0 * v 1 * f v) volume ∧
      0 < m * ∫ v, v 0 * v 1 * f v := by
  obtain ⟨hraw, hsplit⟩ := MathlibExt.Physics.momentum_flux_bulk_centered
    m f hm hf hf_nonneg hf_integrable hf_second hn_pos
  refine ⟨hraw 0 1, ?_⟩
  have h := hsplit 0 1
  change m * (∫ v, v 0 * v 1 * f v) =
    m * (∫ v, f v) * ((∫ v, v 0 * f v) / (∫ v, f v)) *
      ((∫ v, v 1 * f v) / (∫ v, f v)) +
        m * (∫ v, (v 0 - (∫ w, w 0 * f w) / (∫ w, f w)) *
          (v 1 - (∫ w, w 1 * f w) / (∫ w, f w)) * f v) at h
  rw [hcross, mul_zero, add_zero] at h
  rw [h]
  exact mul_pos (mul_pos (mul_pos hm hn_pos) (div_pos hflux0 hn_pos))
    (div_pos hflux1 hn_pos)

end MathlibExtTest.Physics.MomentumFluxBulkCentered
