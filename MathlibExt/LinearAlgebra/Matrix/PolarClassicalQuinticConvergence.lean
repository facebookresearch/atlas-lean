/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence of the classical quintic polar iteration

The scalar iterates increase to one on `(0, 1]`. In compact singular-vector coordinates the
matrix iterates have these scalar iterates on their diagonal. The limit is the canonical polar
factor, including for rank-deficient and rank-zero inputs.
-/

namespace Matrix

open Filter Function Polynomial Set
open scoped Topology

private lemma classicalQuintic_apply (x : ℝ) :
    oddPolarScalarEval polarClassicalQuintic x = (15 * x - 10 * x ^ 3 + 3 * x ^ 5) / 8 := by
  simp only [oddPolarScalarEval, polarClassicalQuintic, eval_add, eval_C, eval_monomial, pow_one]
  ring

private lemma classicalQuintic_sub (x : ℝ) :
    oddPolarScalarEval polarClassicalQuintic x - x = x * (1 - x ^ 2) * (7 - 3 * x ^ 2) / 8 := by
  rw [classicalQuintic_apply]
  ring

private lemma one_sub_classicalQuintic (x : ℝ) :
    1 - oddPolarScalarEval polarClassicalQuintic x = (1 - x) ^ 3 * (3 * x ^ 2 + 9 * x + 8) / 8 := by
  rw [classicalQuintic_apply]
  ring

private lemma tendsto_classicalQuinticScalar {x : ℝ} (hx : x ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarScalarEval polarClassicalQuintic)^[k] x) atTop (𝓝 1) := by
  let p := oddPolarScalarEval polarClassicalQuintic
  let u : ℕ → ℝ := fun k => p^[k] x
  have hstep {y : ℝ} (hy : y ∈ Ioc 0 1) : y ≤ p y ∧ p y ≤ 1 := by
    have hsq : y ^ 2 ≤ 1 := pow_le_one₀ hy.1.le hy.2
    constructor
    · apply sub_nonneg.mp
      change 0 ≤ oddPolarScalarEval polarClassicalQuintic y - y
      rw [classicalQuintic_sub]
      exact div_nonneg (mul_nonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hsq)) (by linarith))
        (by norm_num)
    · apply sub_nonneg.mp
      change 0 ≤ 1 - oddPolarScalarEval polarClassicalQuintic y
      rw [one_sub_classicalQuintic]
      exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _)
        (by nlinarith [sq_nonneg y, hy.1])) (by norm_num)
  have hsucc (k : ℕ) : u (k + 1) = p (u k) := Function.iterate_succ_apply' p k x
  have hu (k : ℕ) : u k ∈ Ioc 0 1 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [hsucc]
      exact ⟨ih.1.trans_le (hstep ih).1, (hstep ih).2⟩
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hsucc]
    exact (hstep (hu k)).1
  have hbdd : BddAbove (range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hu k).2
  let L := ⨆ k, u k
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hLpos : 0 < L := hx.1.trans_le (hmono.ge_of_tendsto hlim 0)
  have hLle : L ≤ 1 := le_of_tendsto hlim (Eventually.of_forall fun k => (hu k).2)
  have hp : Continuous p := by
    change Continuous (fun y => oddPolarScalarEval polarClassicalQuintic y)
    simp_rw [classicalQuintic_apply]
    exact (((continuous_id.const_mul 15).sub ((continuous_id.pow 3).const_mul 10)).add
      ((continuous_id.pow 5).const_mul 3)).div_const 8
  have hfixed : p L = L := isFixedPt_of_tendsto_iterate hlim hp.continuousAt
  have hL : L = 1 := by
    apply hLle.antisymm
    by_contra! hlt
    have hsq : L ^ 2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hlt hLpos.le (by decide : (2 : ℕ) ≠ 0)
    have hinc : 0 < p L - L := by
      change 0 < oddPolarScalarEval polarClassicalQuintic L - L
      rw [classicalQuintic_sub]
      exact div_pos (mul_pos (mul_pos hLpos (sub_pos.mpr hsq)) (by linarith)) (by norm_num)
    simp [hfixed] at hinc
  simpa only [hL] using hlim

variable {m n r : ℕ}

-- Monotone convergence on $(0,1]$ follows from $p(x)-x=x(1-x^2)(7-3x^2)/8$ and
-- $p'(x)=15(1-x^2)^2/8$.
/-- **Convergence of the classical quintic iteration to the polar factor.** With
$p(x)=(15x-10x^3+3x^5)/8$, iterating the classical quintic on a compact SVD with positive singular
values in $(0,1]$ converges to the canonical polar factor.

Source: N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign
Methods and Their Application to the Muon Algorithm*, ICLR 2026, §1.2, for the polynomial (also
arXiv:2505.16932v5, §1.2). -/
public theorem tendsto_polarClassicalQuintic_iterate (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ)
    (hs : ∀ i, s i ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  have hpolar : X.polarFactor = U * Vᵀ := by
    rw [hX]
    exact polarFactor_compact_svd U V s hU hV (fun i => (hs i).1)
  rw [hpolar]
  have hiter (k : ℕ) : (oddPolarPolynomialEval polarClassicalQuintic)^[k] X =
      U * diagonal (fun i => (oddPolarScalarEval polarClassicalQuintic)^[k] (s i)) * Vᵀ := by
    rw [hX, oddPolarPolynomialEval_iterate_factorization polarClassicalQuintic U V s hU hV]
  simp_rw [hiter]
  have hlim : Tendsto (fun k : ℕ => fun i => (oddPolarScalarEval polarClassicalQuintic)^[k] (s i))
      atTop (𝓝 (fun _ : Fin r => (1 : ℝ))) :=
    tendsto_pi_nhds.2 fun i => tendsto_classicalQuinticScalar (hs i)
  have hcontinuous : Continuous (fun d : Fin r → ℝ => U * diagonal d * Vᵀ) :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  simpa only [Function.comp_def, diagonal_one, Matrix.mul_one] using
    (hcontinuous.tendsto (fun _ => 1)).comp hlim

end Matrix
