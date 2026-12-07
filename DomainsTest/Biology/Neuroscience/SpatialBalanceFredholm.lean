/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SpatialBalanceFredholm

/-! # A realizable excitatory/inhibitory Green network and boundary cases -/

namespace DomainsTest.Biology.Neuroscience.SpatialBalanceFredholm

open Domains.Biology.Neuroscience.SpatialBalanceFredholm
open MathlibExt.Analysis.ODE.GreensOperator
open MeasureTheory Set Matrix Filter
open scoped Matrix Topology

noncomputable section

private abbrev W : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 2, -3]
private abbrev q : Fin 2 → ℝ := ![4 / 5, 1 / 5]
private abbrev strength : Matrix (Fin 2) (Fin 2) ℝ := fun a b => W a b / q b

-- The column signs, fractions and connection probabilities all come from the same parameters.
private theorem physical_parameters :
    (∀ b, 0 < q b) ∧ ∑ b, q b = 1 ∧
    (∀ a, 0 < strength a 0 ∧ strength a 1 < 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 12 * (1 / 12) * greensKernel x y ∈ Icc 0 1) ∧
    weights (fun _ _ => 1 / 12) strength q = W := by
  refine ⟨?_, ?_, ?_, (connection_probability_iff _).2 (by constructor <;> norm_num), ?_⟩
  · intro b; fin_cases b <;> norm_num [q]
  · norm_num [Fin.sum_univ_two, q]
  · intro a; fin_cases a <;> norm_num [strength, W, q]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [weights, strength, W, q]

private theorem balanced_positive :
    recurrent W (sineProfile fun _ => Real.pi ^ 2) + sineProfile (fun _ => 1) = 0 ∧
    (∀ a, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 < sineProfile (fun _ => Real.pi ^ 2) a x) := by
  refine ⟨(sine_balance_iff ..).2 ?_, sineProfile_active (fun _ => by positivity)⟩
  funext a
  fin_cases a <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

-- Equal positive amplitudes solve the actual rectified equation for every positive size.
private theorem finite_positive (N : ℕ) (hN : 0 < N) :
    let R := fun _ : Fin 2 => Real.pi ^ 2 / (1 + (Real.sqrt N)⁻¹ * Real.pi ^ 2)
    Rectified N W (sineProfile fun _ => 1) (sineProfile R) (fun _ => 1) := by
  dsimp only
  apply (rectified_sine_iff hN W _ _ _ (fun _ => zero_lt_one) (fun _ => by positivity)).2
  funext a
  fin_cases a <;>
    simp [modeMatrix, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] <;>
    field_simp <;> ring

private theorem signed_not_active :
    recurrent W (sineProfile fun _ => -(Real.pi ^ 2)) + sineProfile (fun _ => -1) = 0 ∧
    (∀ a, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), sineProfile (fun _ => -(Real.pi ^ 2)) a x < 0) := by
  constructor
  · apply (sine_balance_iff ..).2
    funext a
    fin_cases a <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · intro a
    filter_upwards [sineProfile_ae (fun _ => -(Real.pi ^ 2)) a,
      sineProfile_ae (fun _ => Real.pi ^ 2) a, balanced_positive.2 a] with x hx hp hpos
    rw [hx, neg_mul]
    exact neg_neg_of_pos (hp ▸ hpos)

-- The limiting profiles exist here, not just their scalar coefficients.
private theorem limit_in_L2 :
    Tendsto (fun N : ℕ => sineProfile ((modeMatrix W (fun _ => 1) (Real.sqrt N)⁻¹)⁻¹ *ᵥ
      (Real.pi ^ 2 • (fun _ => (1 : ℝ))))) atTop (𝓝 (sineProfile fun _ => Real.pi ^ 2)) := by
  have hdet : W.det ≠ 0 := by norm_num [Matrix.det_fin_two, W]
  have he := (nonsingular_sine_balance W _ _ hdet).mp balanced_positive.1
  rw [he]
  exact (nonresonant_sine_limit W (fun _ => 1) _ hdet).2

-- A nonzero sinusoidal input on a resonant mode makes the two rows inconsistent.
private theorem resonant_no_solution :
    ¬ ∃ R, modeMatrix (Real.pi ^ 2 • (!![3, -2; 2, -1] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => 1) 1 *ᵥ R = Real.pi ^ 2 • ![1, 0] := by
  rintro ⟨R, h⟩
  have he := congrFun h 0
  have hi := congrFun h 1
  simp [modeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] at he hi
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

-- Turning off both connections and drive leaves any constant-in-size signed profile
-- undetermined by the zero-current bound. This uses neither an inverse nor a gain law.
private theorem zero_current (N : ℕ) (r : Profiles) : meanCurrent N 0 0 r = 0 := by
  have hz (a : Fin 2) : recurrent 0 r a = 0 := by
    apply Lp.ext
    filter_upwards [recurrent_ae 0 r a, Lp.coeFn_zero ℝ 2
      (volume.restrict (Icc (0 : ℝ) 1))] with x hx h0
    rw [h0]
    simpa using hx
  rw [meanCurrent, show recurrent 0 r = 0 from funext hz, add_zero, smul_zero]

private theorem endpoint_representative (R : Fin 2 → ℝ) (a : Fin 2) :
    (⇑(sineProfile R a) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x => R a * Real.sin (Real.pi * x)) ∧
    R a * Real.sin (Real.pi * 0) = 0 ∧ R a * Real.sin (Real.pi * 1) = 0 := by
  exact ⟨sineProfile_ae R a, by simp, by simp⟩

end

end DomainsTest.Biology.Neuroscience.SpatialBalanceFredholm
