/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.SharedFactorPoisson
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.PoissonMixtureSum
import Mathlib.Tactic.NormNum

/-! Exact moment, distribution and boundary assertions for a shared-factor count vector. -/

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.SharedFactorPoisson
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.SharedFactorPoisson

-- Downstream unfolding uses one shared draw and a finite conditional product. It needs no
-- implementation helper from the defining module, and the resulting law is a probability.
example {ι : Type*} [Fintype ι] (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) :
    law m θ δ = ((factor θ).prod (Measure.pi fun i => factor (δ i))).bind
      (fun z => piPoissonKernel ι (fun i => ((m i : ℝ) * z.1 * z.2 i).toNNReal)) ∧
    IsProbabilityMeasure (law m θ δ) := ⟨rfl, inferInstance⟩

-- The first coordinate has an extra factor; the second has only the common factor.
private def extra (i : Fin 2) : ℝ≥0 := if i = 0 then 1 / 3 else 0
private def means (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 3

-- Holding the mean at two makes the local contribution visible: 6 rather than 4.
example : let p := law (fun _ : Fin 2 => 2) (1 / 2) extra;
    (∑' k : ℕ, (k : ℝ) ^ 2 * p.real {x | x 0 = k}) -
      (∑' k : ℕ, (k : ℝ) * p.real {x | x 0 = k}) ^ 2 = 6 ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * p.real {x | x 1 = k}) -
      (∑' k : ℕ, (k : ℝ) * p.real {x | x 1 = k}) ^ 2 = 4 := by
  dsimp only
  rw [marginal_variance, marginal_variance]
  norm_num [extra]

-- Covariance of different coordinates, subtracting the product of their actual marginal means.
example : let p := law means (1 / 2) extra;
    (∫ n, (n 0 : ℝ) * (n 1 : ℝ) ∂p) -
      (∑' k : ℕ, (k : ℝ) * p.real {x | x 0 = k}) *
      (∑' k : ℕ, (k : ℝ) * p.real {x | x 1 = k}) = 3 := by
  dsimp only
  rw [cross_moment means (1 / 2) extra (by decide : (0 : Fin 2) ≠ 1),
    (marginal_mean means (1 / 2) extra 0).tsum_eq,
    (marginal_mean means (1 / 2) extra 1).tsum_eq]
  norm_num [means]

-- On the unmodulated coordinate the whole mass function, not just two moments, is NB.
example (k : ℕ) : (law means (1 / 2) extra).real {x | x 1 = k} = negBinomialReal 2 3 k := by
  rw [marginal_mass_common_only means (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) extra 1
    (by norm_num [extra])]
  norm_num [means]

-- A zero mean gives the point mass at zero even while both gamma factors vary.
example (θ δ : ℝ≥0) (k : ℕ) :
    (law (fun _ : Unit => 0) θ (fun _ => δ)).real {x | x () = k} =
      if k = 0 then 1 else 0 := by
  rw [marginal_mass]
  have hz : rateLaw 0 θ δ = Measure.dirac 0 := by simp [rateLaw, Measure.map_const]
  rw [hz, poissonMixtureReal_dirac]
  cases k <;> simp

-- Without a common random factor the distinct-coordinate raw moment is the product of means.
example : ∫ n, (n 0 : ℝ) * (n 1 : ℝ) ∂law means 0 extra = 6 := by
  rw [cross_moment means 0 extra (by decide : (0 : Fin 2) ≠ 1)]
  norm_num [means]

-- Freeze the shared multiplier at u: the remaining local rates are independent. This is
-- the conditional use of the convolution theorem, not an unconditional convolution.
example (u : ℝ≥0) : let ν := fun i => rateLaw (means i * u) 0 (extra i);
    poissonMixtureReal ((Measure.pi ν).map fun v => ∑ i, v i) 0 =
      ∏ i, poissonMixtureReal (ν i) 0 := by
  dsimp only
  rw [poissonMixtureReal_pi_map_sum (fun i => rate_nonneg (means i * u) 0 (extra i)),
    Finset.piAntidiag_zero, Finset.sum_singleton]
  rfl

private lemma gamma_cube {a : ℝ} (ha : 0 < a) :
    ∫ x, x ^ 3 ∂gammaMeasure a a = (a + 1) * (a + 2) / a ^ 2 := by
  have h := integral_rpow_gammaMeasure ha ha (p := ((3 : ℕ) : ℝ)) (by norm_num; linarith)
  simp only [Real.rpow_natCast] at h
  rw [h, show a + ((3 : ℕ) : ℝ) = ((a + 1) + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith : (a + 1) + 1 ≠ 0),
    Real.Gamma_add_one (by linarith : a + 1 ≠ 0), Real.Gamma_add_one ha.ne']
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne'] <;> ring

-- These unit-mean rates both have second moment two, but disagree at the third moment.
-- Thus replacing two gamma factors by a single gamma with the same dispersion loses information.
example : (∫ r, r ^ 2 ∂rateLaw 1 (1 / 2) (1 / 3)) = (∫ r, r ^ 2 ∂gammaMeasure 1 1) ∧
    (∫ r, r ^ 3 ∂rateLaw 1 (1 / 2) (1 / 3)) = 20 / 3 ∧ (∫ r, r ^ 3 ∂gammaMeasure 1 1) = 6 := by
  have h₂ : factor (1 / 2) = gammaMeasure 2 2 := by norm_num [factor]
  have h₃ : factor (1 / 3) = gammaMeasure 3 3 := by norm_num [factor]
  refine ⟨?_, ?_, ?_⟩
  · rw [rate_pow, h₂, h₃, integral_sq_gammaMeasure (a := 2) (r := 2) (by norm_num) (by norm_num),
      integral_sq_gammaMeasure (a := 3) (r := 3) (by norm_num) (by norm_num),
      integral_sq_gammaMeasure (a := 1) (r := 1) (by norm_num) (by norm_num)]
    norm_num
  · rw [rate_pow, h₂, h₃, gamma_cube (by norm_num : (0 : ℝ) < 2),
      gamma_cube (by norm_num : (0 : ℝ) < 3)]
    norm_num
  · rw [gamma_cube (by norm_num : (0 : ℝ) < 1)]
    norm_num

end MathlibExtTest.Probability.Distributions.SharedFactorPoisson
