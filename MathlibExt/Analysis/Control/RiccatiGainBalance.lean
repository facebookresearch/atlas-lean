/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Riccati gain certificate with an explicit storage balance

The pointwise estimate is algebraic. Passing to an integrated energy gain also needs a
balance law for the quadratic storage. The two measures in the integrated theorem can be
the path law at the endpoints and the occupation measure over a finite time interval.
No stochastic calculus for a particular process is implicit in the balance hypothesis.
In Chen and Ho's Eq. (18), the correction matrix is `C = λ₂ ∑ k, Aₖᵀ P Aₖ`.
A process with persistent changes to its drift need not have this quadratic storage rate.
-/

@[expose] public section

open Matrix MeasureTheory

namespace ControlTheory.QuadraticStorage

variable {n m : Type*} [Fintype n] [Fintype m]

/-- For real matrices `A, P, B, C`, state `x` and input `v`, the stipulated storage rate is
`2 (Px)ᵀ ((A-P)x+Bv) + xᵀCx`. The correction `C` may, for example, be a sum of weighted
quadratic variation terms. This definition does not assert a balance law for any process.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Appendix 1.1, Eq. (A2). -/
noncomputable def feedbackStorageRate (A P : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix n n ℝ) (x : n → ℝ) (v : m → ℝ) : ℝ :=
  2 * ((P *ᵥ x) ⬝ᵥ (A *ᵥ x - P *ᵥ x + B *ᵥ v)) + x ⬝ᵥ (C *ᵥ x)

private theorem scaled_cross_le (a v : m → ℝ) {e : ℝ} (he : 0 < e) :
    2 * (a ⬝ᵥ v) ≤ e⁻¹ * (a ⬝ᵥ a) + e * (v ⬝ᵥ v) := by
  have hi (i : m) : 2 * (a i * v i) ≤ e⁻¹ * (a i * a i) + e * (v i * v i) := by
    apply (mul_le_mul_iff_of_pos_left he).mp
    field_simp [he.ne']
    nlinarith [sq_nonneg (a i - e * v i)]
  simpa only [dotProduct, Finset.mul_sum, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

/-- For `e > 0`, symmetric real `P`, and negative semidefinite
`AᵀP + PA - P² + (1/e) PBBᵀP + Q + C`, every state `x` and disturbance `v` satisfy
`xᵀQx + ‖Px‖² + feedbackStorageRate A P B C x v ≤ e ‖v‖²`, with Euclidean squares.
There is no sign requirement on `C` separately and no attainment conclusion.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Eqs. (17)–(18), (A2);
the pointwise inequality with a general correction matrix is derived here. -/
theorem riccati_supply_le (A P Q C : Matrix n n ℝ) (B : Matrix n m ℝ) {e : ℝ}
    (he : 0 < e) (hP : Pᵀ = P)
    (hR : (-(Aᵀ * P + P * A - P * P + e⁻¹ • (P * B * Bᵀ * P) + Q + C)).PosSemidef)
    (x : n → ℝ) (v : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + feedbackStorageRate A P B C x v ≤
      e * (v ⬝ᵥ v) := by
  have sym (w : n → ℝ) : x ⬝ᵥ (P *ᵥ w) = (P *ᵥ x) ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP]
  have moveB (w : m → ℝ) : (P *ᵥ x) ⬝ᵥ (B *ᵥ w) = (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ w := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hr := hR.dotProduct_mulVec_nonneg x
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg, add_mulVec, sub_mulVec,
    smul_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hr
  rw [dotProduct_transpose_mulVec A x (P *ᵥ x), sym (A *ᵥ x), sym (P *ᵥ x),
    sym (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x))), moveB (Bᵀ *ᵥ (P *ᵥ x))] at hr
  unfold feedbackStorageRate
  rw [dotProduct_add, dotProduct_sub, moveB]
  linarith [scaled_cross_le (Bᵀ *ᵥ (P *ᵥ x)) v he]

/-- Let `e > 0`, `0 ≤ P ≤ e I` in semidefinite order, and suppose the Riccati matrix
`AᵀP + PA - P² + (1/e) PBBᵀP + Q + C` is negative semidefinite. For initial and final
states on one measure space and state/input observations on another, suppose the mean
change of `xᵀPx` equals the integral of `2(Px)ᵀ((A-P)x+Bv) + xᵀCx`. Assume integrability
of this change, initial squared norm, running cost, storage rate and squared input norm,
and a positive denominator. Then the integrated cost `xᵀQx + ‖Px‖²` divided by initial
energy plus input energy is at most `e`. This is conditional on the storage balance,
not an assertion that any particular stochastic dynamics satisfy it.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Eqs. (8), (17)–(19), (A2);
the implication with explicit integral hypotheses is derived here. -/
theorem gain_le_of_riccati_balance [DecidableEq n] {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) (ν : Measure S)
    (A P Q C : Matrix n n ℝ) (B : Matrix n m ℝ) {e : ℝ} (he : 0 < e)
    (hP : P.PosSemidef) (hcap : (e • (1 : Matrix n n ℝ) - P).PosSemidef)
    (hR : (-(Aᵀ * P + P * A - P * P + e⁻¹ • (P * B * Bᵀ * P) + Q + C)).PosSemidef)
    (initial final : Ω → n → ℝ) (x : S → n → ℝ) (v : S → m → ℝ)
    (hinit : Integrable (fun ω => initial ω ⬝ᵥ initial ω) μ)
    (hchange : Integrable (fun ω => final ω ⬝ᵥ (P *ᵥ final ω) -
      initial ω ⬝ᵥ (P *ᵥ initial ω)) μ)
    (hcost : Integrable (fun s => x s ⬝ᵥ (Q *ᵥ x s) + (P *ᵥ x s) ⬝ᵥ (P *ᵥ x s)) ν)
    (hrate : Integrable (fun s => feedbackStorageRate A P B C (x s) (v s)) ν)
    (hinput : Integrable (fun s => v s ⬝ᵥ v s) ν)
    (hbalance : (∫ ω, final ω ⬝ᵥ (P *ᵥ final ω) - initial ω ⬝ᵥ (P *ᵥ initial ω) ∂μ) =
      ∫ s, feedbackStorageRate A P B C (x s) (v s) ∂ν)
    (hden : 0 < (∫ ω, initial ω ⬝ᵥ initial ω ∂μ) + ∫ s, v s ⬝ᵥ v s ∂ν) :
    (∫ s, x s ⬝ᵥ (Q *ᵥ x s) + (P *ᵥ x s) ⬝ᵥ (P *ᵥ x s) ∂ν) /
      ((∫ ω, initial ω ⬝ᵥ initial ω ∂μ) + ∫ s, v s ⬝ᵥ v s ∂ν) ≤ e := by
  have hsym : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hs := integral_mono (hcost.add hrate) (hinput.const_mul e)
    (fun s => riccati_supply_le A P Q C B he hsym hR (x s) (v s))
  have hb := integral_mono (hinit.const_mul (-e)) hchange (fun ω => by
    have h₁ := hcap.dotProduct_mulVec_nonneg (initial ω)
    have h₂ := hP.dotProduct_mulVec_nonneg (final ω)
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h₁ h₂
    dsimp
    linarith)
  rw [integral_const_mul, hbalance] at hb
  change (∫ s, (x s ⬝ᵥ (Q *ᵥ x s) + (P *ᵥ x s) ⬝ᵥ (P *ᵥ x s)) +
    feedbackStorageRate A P B C (x s) (v s) ∂ν) ≤ ∫ s, e * (v s ⬝ᵥ v s) ∂ν at hs
  rw [integral_add hcost hrate, integral_const_mul] at hs
  apply (div_le_iff₀ hden).mpr
  linarith only [hb, hs]

end ControlTheory.QuadraticStorage
