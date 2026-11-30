/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import CSLibExt.MachineLearning.OnlineNewtonPotential
public import MathlibExt.Analysis.Convex.ExpConcave
public import MathlibExt.Analysis.Convex.GeneralizedProjection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Online Newton Step regret bound

This module states the regret bound for the Online Newton Step algorithm for
exp-concave losses (E. Hazan, *Introduction to Online Convex Optimization*,
2nd ed., arXiv:1909.05207v3, Chapter 4): Algorithm 12 (Online Newton Step),
Lemma 4.3 (exp-concave quadratic lower bound), the proof of Lemma 4.6
(explicit regret bound before the parameter choice), and Theorem 4.5 (tuned
form).

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. Both bounds
are on the cumulative regret against any point of the set. The explicit form
additionally assumes a positive step and initial precision satisfying both
step restrictions (twice the step at most the exp-concavity parameter, and
twice the step times the product of the two bounds at most one). The tuned
form instead assumes positive bounds and horizon at least four, with the two
parameter choices `γ = min (1 / (G * D)) α / 2` and
`ε = 1 / (γ ^ 2 * D ^ 2)` written out.

The algorithm maintains the Gram matrix `A t = ε • 1 + ∑ s < t, g s * (g s)ᵀ`
over the observed gradients and plays generalized projections of Newton steps:
round `0` plays the initial point in `K`, and round `t + 1` plays the
generalized projection of `x t - γ⁻¹ • (A (t + 1))⁻¹ * g t` onto `K` in the
`A (t + 1)`-norm. The generalized-projection API lives in
`MathlibExt.Analysis.Convex.GeneralizedProjection`.

Two regret forms are stated. The explicit bound is
`d / (2 * γ) * log (1 + T * G ^ 2 / ε) + γ * ε * D ^ 2 / 2` for general
positive `γ` and `ε`. The tuned form is `2 * (1 / α + G * D) * d * log T`,
with `γ = min (1 / (G * D)) α / 2`, `ε = 1 / (γ ^ 2 * D ^ 2)` and `4 ≤ T`.

## Main results

* `IsONSRun`: the Online Newton Step run predicate.
* `ons_regret_le`: the explicit regret bound.
* `ons_regret_le_hazan`: the tuned regret bound.
-/

@[expose] public section

open scoped InnerProductSpace
open scoped Matrix

namespace Cslib.MachineLearning.OnlineNewtonStep

open LinearBandit
open MathlibExt.Analysis.Convex.GeneralizedProjection

variable {ι : Type*} [Fintype ι]

private theorem toQuadraticForm'_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

private theorem transpose_eq_of_posSemidef {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  ext i j
  have h2 := congrFun (congrFun hA.isHermitian j) i
  rw [Matrix.conjTranspose_apply, star_trivial] at h2
  rw [Matrix.transpose_apply]
  exact h2.symm

private theorem dot_mulVec_symm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w) =
      WithLp.ofLp w ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private theorem quadForm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ Matrix.toQuadraticForm' A (WithLp.ofLp v) := by
  have h := hA.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  simpa [toQuadraticForm'_apply] using h

private theorem quadForm_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (v + w)) =
      Matrix.toQuadraticForm' A (WithLp.ofLp v) +
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) +
      Matrix.toQuadraticForm' A (WithLp.ofLp w) := by
  have hsym := dot_mulVec_symm A hT w v
  simp only [toQuadraticForm'_apply, WithLp.ofLp_add, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add]
  linarith

private theorem quadForm_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (c • v)) =
      c ^ 2 * Matrix.toQuadraticForm' A (WithLp.ofLp v) := by
  simp only [toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem quadForm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (v - w)) =
      Matrix.toQuadraticForm' A (WithLp.ofLp v) -
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) +
      Matrix.toQuadraticForm' A (WithLp.ofLp w) := by
  have hsub : v - w = v + (-1 : ℝ) • w := by module
  rw [hsub, quadForm_add A hT v ((-1 : ℝ) • w)]
  have hcross : WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp ((-1 : ℝ) • w)) =
      - (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [hcross, quadForm_smul]
  ring

variable [DecidableEq ι]

/-- An Online Newton Step run over `K` with step parameter `γ`, initial
precision `ε`, supplied directions `g` and plays `x`: the algebraic update
for supplied directions, with no positivity hypotheses. Round `0` plays the
initial point in `K`, and each round `t + 1` plays a generalized projection
onto `K`, for the quadratic objective of the post-update Gram matrix
`ε • 1 + ∑ s < t + 1, g s * (g s)ᵀ` (which includes the round-`t` direction),
of the Newton step `x t - γ⁻¹ • A⁻¹ * g t`. With zero initial precision
and every supplied direction zero, the quadratic objective is identically
zero, so every sequence inside the feasible set satisfies the predicate
for any step. For convex sets and positive parameters the matrices are
positive definite and it is Algorithm 12 of the book. -/
def IsONSRun (K : Set (EuclideanSpace ℝ ι)) (γ ε : ℝ)
    (g x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 ∈ K ∧ ∀ t,
    IsGenProj K (ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s)) (t + 1))
      (x t - γ⁻¹ • WithLp.toLp 2
        ((ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s)) (t + 1))⁻¹ *ᵥ
          WithLp.ofLp (g t)))
      (x (t + 1))

private theorem inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Explicit Online Newton Step regret bound: cumulative regret against any
point of the set, from the pre-tuning inequality in the proof of Lemma 4.6
and the log-determinant estimate in the proof of Theorem 4.5 of E. Hazan,
*Introduction to Online Convex Optimization*, second edition.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. The step
and the initial precision are positive and satisfy both step restrictions:
twice the step at most the exp-concavity parameter, and twice the step times
the product of the two bounds at most one. -/
theorem ons_regret_le {K : Set (EuclideanSpace ℝ ι)} {f : ℕ → EuclideanSpace ℝ ι → ℝ}
    {g x : ℕ → EuclideanSpace ℝ ι} {α γ ε G D : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε)
    (hexp : ∀ t, ConcaveOn ℝ K fun z => Real.exp (-(α * f t z)))
    (hKb : Bornology.IsBounded K) (hD : Metric.diam K ≤ D)
    (hsub : ∀ t, ∀ z ∈ K, f t (x t) + ⟪g t, z - x t⟫_ℝ ≤ f t z)
    (hG : ∀ t, ‖g t‖ ≤ G) (hγα : 2 * γ ≤ α) (hγGD : 2 * γ * (G * D) ≤ 1)
    (hrun : IsONSRun K γ ε g x) {u : EuclideanSpace ℝ ι} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      (Fintype.card ι : ℝ) / (2 * γ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) +
        γ * ε * D ^ 2 / 2 := by
  have hmem : ∀ t, x t ∈ K := by
    intro t
    cases t with
    | zero => exact hrun.1
    | succ n => exact (hrun.2 n).1
  have hKcvx : Convex ℝ K := (hexp 0).1
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hseed : (ε • (1 : Matrix ι ι ℝ)).PosDef := by
    have hdiag : ε • (1 : Matrix ι ι ℝ) =
        Matrix.diagonal (fun _ : ι => ε) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.smul_apply]
      · simp [Matrix.smul_apply, h]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun _ => hε
  have hA : ∀ t, (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
      (fun s => WithLp.ofLp (g s)) t).PosDef := fun t =>
    ellipticalGram_posDef hseed _ t
  have hsq : ∀ t, WithLp.ofLp (g t) ⬝ᵥ WithLp.ofLp (g t) = ‖g t‖ ^ 2 := by
    intro t
    rw [← inner_eq_dotProduct]
    exact_mod_cast inner_self_eq_norm_sq_to_K (g t)
  have hnorm : ∀ t < T, Real.sqrt ((fun s => WithLp.ofLp (g s)) t ⬝ᵥ
      (fun s => WithLp.ofLp (g s)) t) ≤ G := by
    intro t _
    change Real.sqrt (WithLp.ofLp (g t) ⬝ᵥ WithLp.ofLp (g t)) ≤ G
    rw [hsq t, Real.sqrt_sq (norm_nonneg _)]
    exact hG t
  have hlog := logDetPotential ε hε (fun s => WithLp.ofLp (g s)) T G hnorm
  obtain ⟨hlog1, hlog2⟩ := hlog
  set A : ℕ → Matrix ι ι ℝ :=
    ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s))
    with hAdef
  have hA0 : A 0 = ε • (1 : Matrix ι ι ℝ) := by
    rw [hAdef]
    exact ellipticalGram_zero _ _
  have hround : ∀ t : ℕ, f t (x t) - f t u ≤
      (γ / 2) * (Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
        Matrix.toQuadraticForm' (A (t + 1))
          (WithLp.ofLp (x (t + 1) - u))) +
      (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ
        ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) := by
    intro t
    have hproj : IsGenProj K (A (t + 1)) (x t - γ⁻¹ •
        WithLp.toLp 2 ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) (x (t + 1)) :=
      hrun.2 t
    set At : Matrix ι ι ℝ := A (t + 1)
    have hAt : At.PosDef := hA (t + 1)
    have hAtps : At.PosSemidef := hAt.posSemidef
    have hTt : Atᵀ = At := transpose_eq_of_posSemidef hAtps
    have hdet : IsUnit At.det := isUnit_iff_ne_zero.mpr (ne_of_gt hAt.det_pos)
    have hAA : At * At⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    set w : ι → ℝ := At⁻¹ *ᵥ WithLp.ofLp (g t) with hw
    set ny : EuclideanSpace ℝ ι :=
      x t - γ⁻¹ • WithLp.toLp 2 w with hny
    have hQt : Matrix.toQuadraticForm' At (WithLp.ofLp (x (t + 1) - u)) ≤
        Matrix.toQuadraticForm' At (WithLp.ofLp (ny - u)) :=
      quadForm_le_of_isGenProj hAtps hKcvx hproj hu
    have hAw : At *ᵥ w = WithLp.ofLp (g t) := by
      rw [hw, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    have hxny : x t - ny = γ⁻¹ • WithLp.toLp 2 w := by
      rw [hny]
      module
    have hbil : WithLp.ofLp (x t - u) ⬝ᵥ (At *ᵥ WithLp.ofLp (x t - ny)) =
        γ⁻¹ * ⟪g t, x t - u⟫_ℝ := by
      rw [hxny, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul, hAw,
        dotProduct_comm (WithLp.ofLp (x t - u)) (WithLp.ofLp (g t)),
        ← inner_eq_dotProduct]
    have hNewton : ⟪g t, x t - u⟫_ℝ =
        γ * (WithLp.ofLp (x t - u) ⬝ᵥ (At *ᵥ WithLp.ofLp (x t - ny))) := by
      rw [hbil, ← mul_assoc, mul_inv_cancel₀ hγne, one_mul]
    have hpara : 2 * (WithLp.ofLp (x t - u) ⬝ᵥ
        (At *ᵥ WithLp.ofLp (x t - ny))) =
        Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' At (WithLp.ofLp (ny - u)) +
          Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny)) := by
      have hsub := quadForm_sub At hTt (x t - u) (x t - ny)
      have hde : (x t - u) - (x t - ny) = ny - u := by module
      rw [hde] at hsub
      linarith
    have htmp : γ * (WithLp.ofLp (x t - u) ⬝ᵥ
        (At *ᵥ WithLp.ofLp (x t - ny))) =
        (γ / 2) * (2 * (WithLp.ofLp (x t - u) ⬝ᵥ
          (At *ᵥ WithLp.ofLp (x t - ny)))) := by ring
    have hJeq2 : ⟪g t, x t - u⟫_ℝ = (γ / 2) *
        (Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' At (WithLp.ofLp (ny - u)) +
          Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny))) := by
      rw [hNewton, htmp, hpara]
    have hgle : ⟪g t, x t - u⟫_ℝ ≤ (γ / 2) *
        (Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' At (WithLp.ofLp (x (t + 1) - u))) +
        (γ / 2) * Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny)) := by
      have hgoal : (γ / 2) * (Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' At (WithLp.ofLp (x (t + 1) - u))) +
          (γ / 2) * Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny)) =
          (γ / 2) * (Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
            Matrix.toQuadraticForm' At (WithLp.ofLp (x (t + 1) - u)) +
            Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny))) := by ring
      rw [hJeq2, hgoal]
      exact mul_le_mul_of_nonneg_left (by linarith [hQt]) (by positivity)
    have hxnyQ : Matrix.toQuadraticForm' At (WithLp.ofLp (x t - ny)) =
        γ⁻¹ ^ 2 * (WithLp.ofLp (g t) ⬝ᵥ (At⁻¹ *ᵥ WithLp.ofLp (g t))) := by
      rw [hxny, quadForm_smul]
      have hQw : Matrix.toQuadraticForm' At (WithLp.ofLp (WithLp.toLp 2 w)) =
          WithLp.ofLp (g t) ⬝ᵥ (At⁻¹ *ᵥ WithLp.ofLp (g t)) := by
        have e1 : WithLp.ofLp (WithLp.toLp 2 w) = w := WithLp.ofLp_toLp 2 w
        rw [toQuadraticForm'_apply, e1, hAw, hw, dotProduct_comm]
      rw [hQw]
    have hgg : (γ / 2) * (γ⁻¹ ^ 2) = (2 * γ)⁻¹ := by
      field_simp
    have hJbound : ⟪g t, x t - u⟫_ℝ ≤ (γ / 2) *
        (Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' At (WithLp.ofLp (x (t + 1) - u))) +
        (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ
          (At⁻¹ *ᵥ WithLp.ofLp (g t))) := by
      rw [hxnyQ] at hgle
      have htmp2 : (γ / 2) * (γ⁻¹ ^ 2 * (WithLp.ofLp (g t) ⬝ᵥ
          (At⁻¹ *ᵥ WithLp.ofLp (g t)))) =
          (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ
            (At⁻¹ *ᵥ WithLp.ofLp (g t))) := by
        rw [← hgg]
        ring
      rw [htmp2] at hgle
      exact hgle
    have h43 := MathlibExt.Analysis.Convex.ExpConcave.quadratic_lower_bound hα
      (hexp t) hKb hD hu (hmem t) (hsub t) (hG t) hγα hγGD
    have hJi : ⟪g t, u - x t⟫_ℝ = -⟪g t, x t - u⟫_ℝ := by
      rw [show u - x t = -(x t - u) by module, inner_neg_right]
    rw [hJi] at h43
    have hsqJ : (-⟪g t, x t - u⟫_ℝ) ^ 2 = ⟪g t, x t - u⟫_ℝ ^ 2 := by ring
    rw [hsqJ] at h43
    have hsucc : At = A t + Matrix.vecMulVec (WithLp.ofLp (g t))
        (WithLp.ofLp (g t)) :=
      ellipticalGram_succ _ _ t
    have hgram : Matrix.toQuadraticForm' At (WithLp.ofLp (x t - u)) =
        Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) +
          ⟪g t, x t - u⟫_ℝ ^ 2 := by
      rw [hsucc]
      simp only [toQuadraticForm'_apply, Matrix.add_mulVec, dotProduct_add]
      have hN : Matrix.vecMulVec (WithLp.ofLp (g t)) (WithLp.ofLp (g t)) *ᵥ
          WithLp.ofLp (x t - u) =
          (WithLp.ofLp (g t) ⬝ᵥ WithLp.ofLp (x t - u)) •
            WithLp.ofLp (g t) := by
        have hop : ∀ c : ℝ, ∀ u : ι → ℝ, MulOpposite.op c • u = c • u := by
          intro c u
          simp
        rw [Matrix.vecMulVec_mulVec, hop]
      rw [hN, dotProduct_smul, smul_eq_mul]
      have hJ : ⟪g t, x t - u⟫_ℝ =
          WithLp.ofLp (g t) ⬝ᵥ WithLp.ofLp (x t - u) :=
        inner_eq_dotProduct _ _
      rw [hJ, dotProduct_comm (WithLp.ofLp (x t - u)) (WithLp.ofLp (g t))]
      ring
    rw [hgram] at hJbound
    linarith [hJbound]
  have hsum : ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      ∑ t ∈ Finset.range T, ((γ / 2) *
          (Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
            Matrix.toQuadraticForm' (A (t + 1))
              (WithLp.ofLp (x (t + 1) - u))) +
        (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ
          ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t)))) :=
    Finset.sum_le_sum fun t _ => hround t
  rw [Finset.sum_add_distrib] at hsum
  have htel : ∑ t ∈ Finset.range T,
        ((γ / 2) * Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
          (γ / 2) * Matrix.toQuadraticForm' (A (t + 1))
            (WithLp.ofLp (x (t + 1) - u))) =
      (γ / 2) * Matrix.toQuadraticForm' (A 0) (WithLp.ofLp (x 0 - u)) -
        (γ / 2) * Matrix.toQuadraticForm' (A T) (WithLp.ofLp (x T - u)) := by
    have hsub : ∑ i ∈ Finset.range T,
          ((γ / 2) * Matrix.toQuadraticForm' (A (i + 1))
              (WithLp.ofLp (x (i + 1) - u)) -
            (γ / 2) * Matrix.toQuadraticForm' (A i) (WithLp.ofLp (x i - u))) =
        (γ / 2) * Matrix.toQuadraticForm' (A T) (WithLp.ofLp (x T - u)) -
          (γ / 2) * Matrix.toQuadraticForm' (A 0) (WithLp.ofLp (x 0 - u)) :=
      Finset.sum_range_sub
        (fun t => (γ / 2) *
          Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u))) T
    have hneg : ∑ t ∈ Finset.range T,
          ((γ / 2) * Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
            (γ / 2) * Matrix.toQuadraticForm' (A (t + 1))
              (WithLp.ofLp (x (t + 1) - u))) =
        ∑ t ∈ Finset.range T, -((γ / 2) *
            Matrix.toQuadraticForm' (A (t + 1))
              (WithLp.ofLp (x (t + 1) - u)) -
            (γ / 2) * Matrix.toQuadraticForm' (A t)
              (WithLp.ofLp (x t - u))) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hneg, Finset.sum_neg_distrib, hsub]
    ring
  have hconv : ∑ t ∈ Finset.range T, ((γ / 2) *
        (Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
          Matrix.toQuadraticForm' (A (t + 1))
            (WithLp.ofLp (x (t + 1) - u)))) =
      ∑ t ∈ Finset.range T, ((γ / 2) *
          Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
        (γ / 2) * Matrix.toQuadraticForm' (A (t + 1))
          (WithLp.ofLp (x (t + 1) - u))) := by
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hconv, htel] at hsum
  have hquad : ∑ t ∈ Finset.range T, ((2 * γ)⁻¹ *
      (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t)))) =
      (2 * γ)⁻¹ * ∑ t ∈ Finset.range T,
        (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) :=
    (Finset.mul_sum _ _ _).symm
  rw [hquad] at hsum
  have hlog1' : ∑ t ∈ Finset.range T,
      (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) ≤
      Real.log ((A T).det / (A 0).det) := hlog1
  have hquadle : (2 * γ)⁻¹ * ∑ t ∈ Finset.range T,
      (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) ≤
      (2 * γ)⁻¹ * ((Fintype.card ι : ℝ) *
        Real.log (1 + (T : ℝ) * G ^ 2 / ε)) :=
    mul_le_mul_of_nonneg_left (le_trans hlog1' hlog2) (by positivity)
  have hQ0 : Matrix.toQuadraticForm' (ε • (1 : Matrix ι ι ℝ))
      (WithLp.ofLp (x 0 - u)) =
      ε * (WithLp.ofLp (x 0 - u) ⬝ᵥ WithLp.ofLp (x 0 - u)) := by
    simp only [toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hseedQ : (γ / 2) * Matrix.toQuadraticForm' (A 0)
      (WithLp.ofLp (x 0 - u)) ≤ γ * ε * D ^ 2 / 2 := by
    have hdist : ‖x 0 - u‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hKb (hmem 0) hu).trans hD
    have hnorm0 : WithLp.ofLp (x 0 - u) ⬝ᵥ WithLp.ofLp (x 0 - u) ≤ D ^ 2 := by
      have hsq0 : WithLp.ofLp (x 0 - u) ⬝ᵥ WithLp.ofLp (x 0 - u) =
          ‖x 0 - u‖ ^ 2 := by
        rw [← inner_eq_dotProduct]
        exact_mod_cast inner_self_eq_norm_sq_to_K (x 0 - u)
      rw [hsq0]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hstep : (γ / 2) * (ε * (WithLp.ofLp (x 0 - u) ⬝ᵥ
        WithLp.ofLp (x 0 - u))) ≤ (γ / 2) * (ε * D ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hnorm0 hε.le) (by positivity)
    have heq : (γ / 2) * (ε * D ^ 2) = γ * ε * D ^ 2 / 2 := by ring
    rw [hA0, hQ0, ← heq]
    exact hstep
  have hTnn : (0 : ℝ) ≤ (γ / 2) * Matrix.toQuadraticForm' (A T)
      (WithLp.ofLp (x T - u)) :=
    mul_nonneg (by positivity) (quadForm_nonneg (hA T).posSemidef _)
  have hfinal : (2 * γ)⁻¹ * ((Fintype.card ι : ℝ) *
      Real.log (1 + (T : ℝ) * G ^ 2 / ε)) =
      (Fintype.card ι : ℝ) / (2 * γ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) := by
    rw [div_eq_mul_inv]
    ring
  calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
      ≤ ((γ / 2) * Matrix.toQuadraticForm' (A 0) (WithLp.ofLp (x 0 - u)) -
          (γ / 2) * Matrix.toQuadraticForm' (A T) (WithLp.ofLp (x T - u))) +
        (2 * γ)⁻¹ * ∑ t ∈ Finset.range T,
          (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) := hsum
    _ ≤ γ * ε * D ^ 2 / 2 + (2 * γ)⁻¹ * ((Fintype.card ι : ℝ) *
        Real.log (1 + (T : ℝ) * G ^ 2 / ε)) := by
        linarith [hseedQ, hTnn, hquadle]
    _ = (Fintype.card ι : ℝ) / (2 * γ) *
        Real.log (1 + (T : ℝ) * G ^ 2 / ε) + γ * ε * D ^ 2 / 2 := by
        rw [hfinal]
        ring

/-- Tuned Online Newton Step regret bound (Theorem 4.5), with the parameter
choices `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)` written
out: cumulative regret against any point of the set.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. Both bounds
are positive and the horizon is at least four. -/
theorem ons_regret_le_hazan {K : Set (EuclideanSpace ℝ ι)} {f : ℕ → EuclideanSpace ℝ ι → ℝ}
    {g x : ℕ → EuclideanSpace ℝ ι} {α G D : ℝ}
    (hα : 0 < α) (hG0 : 0 < G) (hD0 : 0 < D)
    (hexp : ∀ t, ConcaveOn ℝ K fun z => Real.exp (-(α * f t z)))
    (hKb : Bornology.IsBounded K) (hD : Metric.diam K ≤ D)
    (hsub : ∀ t, ∀ z ∈ K, f t (x t) + ⟪g t, z - x t⟫_ℝ ≤ f t z)
    (hG : ∀ t, ‖g t‖ ≤ G)
    (hrun : IsONSRun K (min (1 / (G * D)) α / 2)
      (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) g x)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ K) {T : ℕ} (hT : 4 ≤ T) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
  set m : ℝ := min (1 / (G * D)) α with hm
  have hGD : 0 < G * D := mul_pos hG0 hD0
  have hGDne : G * D ≠ 0 := ne_of_gt hGD
  have hmpos : 0 < m := by
    rw [hm]
    exact lt_min (one_div_pos.mpr hGD) hα
  have hmne : m ≠ 0 := ne_of_gt hmpos
  set γ : ℝ := m / 2 with hγdef
  set ε : ℝ := 1 / (γ ^ 2 * D ^ 2) with hεdef
  have hγ : 0 < γ := by
    rw [hγdef]
    linarith [hmpos]
  have hε : 0 < ε := by
    rw [hεdef]
    apply one_div_pos.mpr
    positivity
  have hγα : 2 * γ ≤ α := by
    rw [hγdef, hm]
    have hle : min (1 / (G * D)) α ≤ α := min_le_right _ _
    linarith
  have hγGD : 2 * γ * (G * D) ≤ 1 := by
    rw [hγdef, hm]
    have hle : min (1 / (G * D)) α ≤ 1 / (G * D) := min_le_left _ _
    have h5 : min (1 / (G * D)) α * (G * D) ≤ 1 := by
      calc min (1 / (G * D)) α * (G * D)
          ≤ (1 / (G * D)) * (G * D) :=
            mul_le_mul_of_nonneg_right hle hGD.le
        _ = 1 := one_div_mul_cancel hGDne
    linarith
  have hreg := ons_regret_le hα hγ hε hexp hKb hD hsub hG hγα hγGD hrun hu T
  by_cases hd : Fintype.card ι = 0
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd
    have hsub' : ∀ t, x t = u := by
      intro t
      have hof : WithLp.ofLp (x t) = WithLp.ofLp u := by
        funext i
        exact IsEmpty.elim hempty i
      calc x t = WithLp.toLp 2 (WithLp.ofLp (x t)) :=
            (WithLp.toLp_ofLp 2 (x t)).symm
        _ = WithLp.toLp 2 (WithLp.ofLp u) := by rw [hof]
        _ = u := WithLp.toLp_ofLp 2 u
    have hsum0 : ∑ t ∈ Finset.range T, (f t (x t) - f t u) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hsub' t, sub_self]
    have hcard0 : (Fintype.card ι : ℝ) = 0 := by exact_mod_cast hd
    rw [hsum0, hcard0, mul_zero, zero_mul]
  · have hdpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hd
    have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hdpos
    have hkey : 1 / m ≤ 1 / α + G * D := by
      rw [hm]
      rcases min_choice (1 / (G * D)) α with hcase | hcase
      · rw [hcase, one_div_one_div]
        have h1α : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
        linarith
      · rw [hcase]
        linarith [hGD]
    have h2γ : 2 * γ = m := by
      rw [hγdef]
      ring
    have hcoef : (Fintype.card ι : ℝ) / (2 * γ) ≤
        (Fintype.card ι : ℝ) * (1 / α + G * D) := by
      have h2γpos : (0 : ℝ) < 2 * γ := by linarith [hγ]
      rw [div_le_iff₀ h2γpos]
      have h1 : (1 : ℝ) ≤ (1 / α + G * D) * m := by
        calc (1 : ℝ) = (1 / m) * m := (one_div_mul_cancel hmne).symm
          _ ≤ (1 / α + G * D) * m :=
              mul_le_mul_of_nonneg_right hkey hmpos.le
      calc (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) * 1 := by ring
        _ ≤ (Fintype.card ι : ℝ) * ((1 / α + G * D) * m) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Fintype.card ι : ℝ) * (1 / α + G * D) * (2 * γ) := by
            rw [h2γ]
            ring
    have hT4 : (4 : ℝ) ≤ T := by exact_mod_cast hT
    have hGDγ : G * D * γ ≤ 1 / 2 := by
      rw [hγdef]
      have hmin : m ≤ 1 / (G * D) := by
        rw [hm]
        exact min_le_left _ _
      have h5 : G * D * m ≤ 1 := by
        calc G * D * m ≤ G * D * (1 / (G * D)) :=
              mul_le_mul_of_nonneg_left hmin hGD.le
          _ = 1 := mul_one_div_cancel hGDne
      linarith
    have hεinv : ε⁻¹ = γ ^ 2 * D ^ 2 := by
      rw [hεdef, one_div, inv_inv]
    have hεeq : (T : ℝ) * G ^ 2 / ε = (T : ℝ) * (G * D * γ) ^ 2 := by
      rw [div_eq_mul_inv, hεinv]
      ring
    have hXle : 1 + (T : ℝ) * G ^ 2 / ε ≤ (T : ℝ) := by
      rw [hεeq]
      have hGDγ0 : (0 : ℝ) ≤ G * D * γ := by positivity
      have hsq : (G * D * γ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hGDγ0 hGDγ 2
      have hT0 : (0 : ℝ) ≤ T := by linarith [hT4]
      have h1 : (T : ℝ) * (G * D * γ) ^ 2 ≤ (T : ℝ) * (1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hT0
      linarith [hT4]
    have hXpos : (0 : ℝ) < 1 + (T : ℝ) * G ^ 2 / ε := by
      have h1 : (0 : ℝ) ≤ (T : ℝ) * G ^ 2 / ε := by positivity
      linarith
    have hlogle : Real.log (1 + (T : ℝ) * G ^ 2 / ε) ≤ Real.log T :=
      Real.log_le_log hXpos hXle
    have hlognn : (0 : ℝ) ≤ Real.log (1 + (T : ℝ) * G ^ 2 / ε) := by
      apply Real.log_nonneg
      have h1 : (0 : ℝ) ≤ (T : ℝ) * G ^ 2 / ε := by positivity
      linarith
    have hterm1 : (Fintype.card ι : ℝ) / (2 * γ) *
        Real.log (1 + (T : ℝ) * G ^ 2 / ε) ≤
        (Fintype.card ι : ℝ) * (1 / α + G * D) * Real.log T :=
      mul_le_mul hcoef hlogle hlognn (by positivity)
    have hterm2 : γ * ε * D ^ 2 / 2 ≤ 1 / α + G * D := by
      have hεγ : γ * ε * D ^ 2 / 2 = 1 / (2 * γ) := by
        rw [hεdef]
        field_simp
      rw [hεγ, h2γ]
      exact hkey
    have hlogT1 : (1 : ℝ) ≤ Real.log T := by
      have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have heT : Real.exp 1 < T := lt_of_lt_of_le hexp3 (by linarith)
      have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      rw [h1]
      exact le_of_lt (Real.log_lt_log (Real.exp_pos 1) heT)
    have hdlog : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * Real.log T := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (Fintype.card ι : ℝ) * Real.log T :=
            mul_le_mul hd1 hlogT1 (by norm_num) (by positivity)
    have hnonneg : (0 : ℝ) ≤ 1 / α + G * D := by positivity
    calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
        ≤ (Fintype.card ι : ℝ) / (2 * γ) *
            Real.log (1 + (T : ℝ) * G ^ 2 / ε) + γ * ε * D ^ 2 / 2 := hreg
      _ ≤ (Fintype.card ι : ℝ) * (1 / α + G * D) * Real.log T +
          (1 / α + G * D) := by
          linarith [hterm1, hterm2]
      _ ≤ 2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
          have hle : (1 / α + G * D : ℝ) ≤ (1 / α + G * D) *
              ((Fintype.card ι : ℝ) * Real.log T) := by
            calc (1 / α + G * D : ℝ) = (1 / α + G * D) * 1 := by ring
              _ ≤ (1 / α + G * D) * ((Fintype.card ι : ℝ) * Real.log T) :=
                  mul_le_mul_of_nonneg_left hdlog hnonneg
          linarith [hle]

end Cslib.MachineLearning.OnlineNewtonStep
