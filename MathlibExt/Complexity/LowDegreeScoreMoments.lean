/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut
public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open StatMech.Probability

/-- **Moment growth of a bounded-degree multilinear score.**
On $n$ independent fair signs let $f$ be any real score whose nonzero Fourier terms use
at most $k$ positions. For every real $q\ge2$, its $q$-norm is at most
$(\sqrt{q-1})^k$ times its quadratic norm. Norms are taken with uniform probability,
not counting measure: $\|f\|_q=(\mathbb E|f|^q)^{1/q}$. The conclusion includes the
zero score and constant scores without normalization assumptions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 9.21, p. 262. -/
theorem low_degree_score_moments {n k : ℕ} (f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n f k)
    (q : ℝ) (hq : 2 ≤ q) : bnt_qnorm q f ≤ Real.sqrt (q-1)^k * bnt_qnorm 2 f := by
  classical
  let t := Real.sqrt (q-1); let g := boolNoiseOp t f
  have tp : 1≤t := Real.one_le_sqrt.mpr (by linarith)
  have tn : 0<t := by linarith
  have recover : boolNoiseOp t⁻¹ g=f := by simp [g,boolNoiseOp_boolNoiseOp,tn.ne']
  have hyp : t⁻¹ ≤ Real.sqrt ((2-1)/(q-1))  := by
    norm_num [t,one_div,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2-1)]
  have hc := hypercontractivity_theorem g (by norm_num : (1:ℝ) ≤ 2) hq (inv_nonneg.mpr tn.le) hyp
  rw [recover] at hc; apply hc.trans
  have norm (h : BoolCube n → ℝ) : bnt_qnorm 2 h^2 = ∑ S,boolFourierCoeff n h S^2 :=
    (bnt_qnorm_two_sq h).trans (expect_sq_eq_sum_boolFourierCoeff_sq h)
  have energy : bnt_qnorm 2 g^2 ≤ (t^k*bnt_qnorm 2 f)^2 := by
    rw [norm,mul_pow,norm,mul_sum]; apply sum_le_sum; intro S _
    rw [show boolFourierCoeff n g S = t^S.card*boolFourierCoeff n f S by
      exact boolFourierCoeff_boolNoiseOp ..,mul_pow]
    by_cases le : S.card ≤ k
    · gcongr
    · simp [deg S (lt_of_not_ge le)]
  exact (sq_le_sq₀ (bnt_qnorm_nonneg ..)
    (mul_nonneg (pow_nonneg tn.le _) (bnt_qnorm_nonneg ..))).mp energy

end BooleanCube
