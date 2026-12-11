/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OUMeanInconsistency
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Tests for the stationary OU mean on bounded trees -/

@[expose] public section

open Phylogenetics.OrnsteinUhlenbeck Matrix

-- Zero innovations on a path of total length five attenuate the root by exp (-5α).
example (α z : ℝ) : pathResponse α (fun _ : Unit => 0) [(2, ()), (3, ())] z =
    Real.exp (-5 * α) * z := by
  simp only [pathResponse, add_zero, ← mul_assoc, ← Real.exp_add]
  rw [show -α * 3 + -α * 2 = -5 * α by ring]

-- At zero tip distance the stationary variance is recovered, even for a singleton.
example (α γ : ℝ) : treeCov α γ (fun _ _ : Unit => 0) () () = γ := by
  simp [treeCov]

-- The cited wrong rate really is positive and differs from the true one; its weights and
-- quadratic variance are evaluated with the *working* and *true* matrices, respectively.
example : let α := Real.log 2 / 2
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    let w := meanWeights (treeCov (Real.log 2) 1 d)
    Real.log 2 ≠ α ∧ w 0 = 1 / 2 ∧ w 1 = 1 / 2 ∧ w ⬝ᵥ (treeCov α 1 d *ᵥ w) = 3 / 4 := by
  obtain ⟨hw, hv, _, _, hne⟩ := two_tip_star_equality (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨hne, congrFun hw 0, congrFun hw 1, hv⟩

-- Realize the counterexample with an actual bivariate Gaussian: this checks that the
-- hypotheses on moments in the variance theorem admit a nondegenerate statistical model.
open ProbabilityTheory MeasureTheory

example (m : EuclideanSpace ℝ (Fin 2)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => if i = j then 1 else 1 / 2
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    Var[fun x : EuclideanSpace ℝ (Fin 2) => ∑ i, meanWeights (treeCov (Real.log 2) 1 d) i * x i;
      multivariateGaussian m S] = 3 / 4 := by
  intro S d
  have hs : S.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j; simp [S, conjTranspose_apply, eq_comm]
    · intro x
      simp [S, mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  apply variance_two_tip_star (fun i (x : EuclideanSpace ℝ (Fin 2)) => x i)
  · intro i
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := m) (i := i) hs)
  · intro i j
    rw [covariance_eval_multivariateGaussian hs]
    by_cases hij : i = j
    · simp [S, treeCov, hij]
    · norm_num [S, treeCov, hij, show -(Real.log 2 / 2) * 2 = -Real.log 2 by ring,
        Real.exp_neg, Real.exp_log]
  · exact Real.log_pos (by norm_num)
