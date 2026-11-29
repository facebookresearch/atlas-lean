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
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Online Newton Step regret bound

This module states the regret bound for the Online Newton Step algorithm for
exp-concave losses (E. Hazan, *Introduction to Online Convex Optimization*,
2nd ed., arXiv:1909.05207v3, Chapter 4): Algorithm 12 (Online Newton Step),
Lemma 4.3 (exp-concave quadratic lower bound), the proof of Lemma 4.6
(explicit regret bound before the parameter choice), and Theorem 4.5 (tuned
form).

The algorithm maintains the Gram matrix `A t = ε • 1 + ∑ s < t, g s * (g s)ᵀ`
over the observed gradients and plays generalized projections of Newton steps:
round `0` plays the initial point in `K`, and round `t + 1` plays the
generalized projection of `x t - γ⁻¹ • (A (t + 1))⁻¹ * g t` onto `K` in the
`A (t + 1)`-norm.

Two regret forms are stated. The explicit bound is
`d / (2 * γ) * log (1 + T * G ^ 2 / ε) + γ * ε * D ^ 2 / 2` for general
positive `γ` and `ε`. The tuned form is `2 * (1 / α + G * D) * d * log T`,
with `γ = min (1 / (G * D)) α / 2`, `ε = 1 / (γ ^ 2 * D ^ 2)` and `4 ≤ T`.

## Main results

* `quadForm`: the quadratic form of a matrix at a Euclidean vector.
* `IsGenProj`: generalized projection onto a set.
* `exists_isGenProj`: existence of a generalized projection.
* `quadForm_le_of_isGenProj`: generalized-projection non-expansiveness.
* `IsONSRun`: the Online Newton Step run predicate.
* `ons_regret_le`: the explicit regret bound.
* `ons_regret_le_hazan`: the tuned regret bound.
-/

@[expose] public section

open scoped InnerProductSpace
open scoped Matrix

namespace Cslib.MachineLearning.OnlineNewtonStep

open LinearBandit

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of a matrix at a Euclidean vector, computed on the
underlying function. -/
noncomputable def quadForm (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp v)

/-- Generalized projection of `y` onto `K`: a point `x ∈ K` minimizing the
quadratic distance to `y` over `K`. No definiteness hypothesis on `A`. -/
def IsGenProj (K : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (y x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ K ∧ ∀ z ∈ K, quadForm A (x - y) ≤ quadForm A (z - y)

/-- A generalized projection onto `K` exists whenever `K` is compact and
nonempty. -/
theorem exists_isGenProj {K : Set (EuclideanSpace ℝ ι)} (A : Matrix ι ι ℝ)
    (hK : IsCompact K) (hne : K.Nonempty) (y : EuclideanSpace ℝ ι) :
    ∃ x, IsGenProj K A y x := by
  have hpoly : Continuous fun w : ι → ℝ => w ⬝ᵥ (A *ᵥ w) := by
    have hexpand : (fun w : ι → ℝ => w ⬝ᵥ (A *ᵥ w)) =
        (fun w => ∑ i, (w i * ∑ j, A i j * w j)) := by
      funext w
      simp [dotProduct, Matrix.mulVec]
    rw [hexpand]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    refine Continuous.mul (continuous_apply i) ?_
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact Continuous.mul continuous_const (continuous_apply j)
  have hsub : Continuous fun z : EuclideanSpace ℝ ι => z - y :=
    continuous_id.sub continuous_const
  have hO : Continuous fun z : EuclideanSpace ℝ ι => WithLp.ofLp (z - y) :=
    (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp hsub
  have hcont : Continuous fun z : EuclideanSpace ℝ ι => quadForm A (z - y) :=
    hpoly.comp hO
  obtain ⟨x, hxm, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨x, hxm, fun z hz => hmin hz⟩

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

private theorem quadForm_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ quadForm A v := by
  have h := hA.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  simpa [quadForm] using h

private theorem quadForm_add {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    quadForm A (v + w) = quadForm A v +
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) + quadForm A w := by
  have hsym := dot_mulVec_symm A hT w v
  simp only [quadForm, WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add]
  linarith

private theorem quadForm_smul {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm A (c • v) = c ^ 2 * quadForm A v := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

private theorem quadForm_sub {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    quadForm A (v - w) = quadForm A v -
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) + quadForm A w := by
  have hsub : v - w = v + (-1 : ℝ) • w := by module
  rw [hsub, quadForm_add A hT v ((-1 : ℝ) • w)]
  have hcross : WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp ((-1 : ℝ) • w)) =
      - (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [hcross, quadForm_smul]
  ring

/-- Generalized-projection non-expansiveness: the projected point is no further
from any `u ∈ K` than the unprojected point, when `A` is positive semidefinite
and `K` is convex. -/
theorem quadForm_le_of_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {y x u : EuclideanSpace ℝ ι} (hA : A.PosSemidef) (hK : Convex ℝ K)
    (h : IsGenProj K A y x) (hu : u ∈ K) :
    quadForm A (x - u) ≤ quadForm A (y - u) := by
  obtain ⟨hxK, hmin⟩ := h
  have hT : Aᵀ = A := transpose_eq_of_posSemidef hA
  set d : EuclideanSpace ℝ ι := x - y with hd
  set e : EuclideanSpace ℝ ι := u - x with he
  set C : ℝ := WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp e) with hC
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (0 : ℝ) ≤ 2 * t * C + t ^ 2 * quadForm A e := by
    intro t ht0 ht1
    have hxt : (1 - t) • x + t • u ∈ K :=
      hK hxK hu (by linarith) ht0 (by linarith)
    have hle := hmin _ hxt
    have hdecomp : (1 - t) • x + t • u - y = d + t • e := by
      rw [hd, he]
      module
    rw [hdecomp] at hle
    have hexp := quadForm_add A hT d (t • e)
    have hsm : quadForm A (t • e) = t ^ 2 * quadForm A e :=
      quadForm_smul A t e
    have hcross : WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp (t • e)) = t * C := by
      rw [hC, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [hexp, hcross, hsm] at hle
    linarith
  have hCnn : 0 ≤ C := by
    by_contra hneg
    have hneg : C < 0 := lt_of_not_ge hneg
    by_cases hQ : quadForm A e ≤ 0
    · have h1 := hseg 1 zero_le_one le_rfl
      linarith
    · have hQ : 0 < quadForm A e := lt_of_not_ge hQ
      have hQne : quadForm A e ≠ 0 := ne_of_gt hQ
      set t₀ : ℝ := min 1 (-C / quadForm A e)
      have hC' : 0 < -C := neg_pos.mpr hneg
      have ht0 : 0 < t₀ := lt_min (by norm_num) (div_pos hC' hQ)
      have ht1 : t₀ ≤ 1 := min_le_left _ _
      have htQ : t₀ * quadForm A e ≤ -C := by
        calc t₀ * quadForm A e ≤ (-C / quadForm A e) * quadForm A e :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
          _ = -C := by field_simp
      have h2 := hseg t₀ ht0.le ht1
      have h3 : t₀ * (t₀ * quadForm A e) ≤ t₀ * (-C) :=
        mul_le_mul_of_nonneg_left htQ ht0.le
      have h5 : t₀ * C < 0 := mul_neg_of_pos_of_neg ht0 hneg
      linarith
  have hdecomp2 : y - u = (x - u) - (x - y) := by module
  rw [hdecomp2, quadForm_sub A hT (x - u) (x - y)]
  have hcross2 : WithLp.ofLp (x - u) ⬝ᵥ (A *ᵥ WithLp.ofLp (x - y)) = -C := by
    have hneg : x - u = (-1 : ℝ) • e := by
      rw [he]
      module
    have hsym := dot_mulVec_symm A hT e d
    rw [hneg, ← hd, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hsym, ← hC]
    ring
  rw [hcross2]
  have hqnn : 0 ≤ quadForm A (x - y) := quadForm_nonneg hA _
  linarith

variable [DecidableEq ι]

/-- An Online Newton Step run over `K` with step parameter `γ`, regularization
`ε`, gradients `g` and plays `x`: round `0` plays the initial point in `K`, and
each round `t + 1` plays the generalized projection onto `K`, in the norm of
the post-update Gram matrix `ε • 1 + ∑ s < t + 1, g s * (g s)ᵀ` (which includes
the round-`t` gradient), of the Newton step `x t - γ⁻¹ • A⁻¹ * g t`. -/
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

/-- Explicit Online Newton Step regret bound, from the proof of Lemma 4.6
before the parameter choice. -/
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
      (γ / 2) * (quadForm (A t) (x t - u) -
        quadForm (A (t + 1)) (x (t + 1) - u)) +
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
    have hQt : quadForm At (x (t + 1) - u) ≤ quadForm At (ny - u) :=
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
        quadForm At (x t - u) - quadForm At (ny - u) +
          quadForm At (x t - ny) := by
      have hsub := quadForm_sub At hTt (x t - u) (x t - ny)
      have hde : (x t - u) - (x t - ny) = ny - u := by module
      rw [hde] at hsub
      linarith
    have htmp : γ * (WithLp.ofLp (x t - u) ⬝ᵥ
        (At *ᵥ WithLp.ofLp (x t - ny))) =
        (γ / 2) * (2 * (WithLp.ofLp (x t - u) ⬝ᵥ
          (At *ᵥ WithLp.ofLp (x t - ny)))) := by ring
    have hJeq2 : ⟪g t, x t - u⟫_ℝ = (γ / 2) *
        (quadForm At (x t - u) - quadForm At (ny - u) +
          quadForm At (x t - ny)) := by
      rw [hNewton, htmp, hpara]
    have hgle : ⟪g t, x t - u⟫_ℝ ≤ (γ / 2) *
        (quadForm At (x t - u) - quadForm At (x (t + 1) - u)) +
        (γ / 2) * quadForm At (x t - ny) := by
      have hgoal : (γ / 2) * (quadForm At (x t - u) -
          quadForm At (x (t + 1) - u)) + (γ / 2) * quadForm At (x t - ny) =
          (γ / 2) * (quadForm At (x t - u) -
            quadForm At (x (t + 1) - u) + quadForm At (x t - ny)) := by ring
      rw [hJeq2, hgoal]
      exact mul_le_mul_of_nonneg_left (by linarith [hQt]) (by positivity)
    have hxnyQ : quadForm At (x t - ny) = γ⁻¹ ^ 2 *
        (WithLp.ofLp (g t) ⬝ᵥ (At⁻¹ *ᵥ WithLp.ofLp (g t))) := by
      rw [hxny, quadForm_smul]
      have hQw : quadForm At (WithLp.toLp 2 w) =
          WithLp.ofLp (g t) ⬝ᵥ (At⁻¹ *ᵥ WithLp.ofLp (g t)) := by
        have e1 : WithLp.ofLp (WithLp.toLp 2 w) = w := WithLp.ofLp_toLp 2 w
        rw [show quadForm At (WithLp.toLp 2 w) =
          WithLp.ofLp (WithLp.toLp 2 w) ⬝ᵥ
            (At *ᵥ WithLp.ofLp (WithLp.toLp 2 w)) from rfl,
          e1, hAw, hw, dotProduct_comm]
      rw [hQw]
    have hgg : (γ / 2) * (γ⁻¹ ^ 2) = (2 * γ)⁻¹ := by
      field_simp
    have hJbound : ⟪g t, x t - u⟫_ℝ ≤ (γ / 2) *
        (quadForm At (x t - u) - quadForm At (x (t + 1) - u)) +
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
    have hgram : quadForm At (x t - u) =
        quadForm (A t) (x t - u) + ⟪g t, x t - u⟫_ℝ ^ 2 := by
      rw [hsucc]
      simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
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
      ∑ t ∈ Finset.range T, ((γ / 2) * (quadForm (A t) (x t - u) -
        quadForm (A (t + 1)) (x (t + 1) - u)) +
        (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ
          ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t)))) :=
    Finset.sum_le_sum fun t _ => hround t
  rw [Finset.sum_add_distrib] at hsum
  have htel : ∑ t ∈ Finset.range T, ((γ / 2) * quadForm (A t) (x t - u) -
      (γ / 2) * quadForm (A (t + 1)) (x (t + 1) - u)) =
      (γ / 2) * quadForm (A 0) (x 0 - u) -
        (γ / 2) * quadForm (A T) (x T - u) := by
    have hsub : ∑ i ∈ Finset.range T, ((γ / 2) * quadForm (A (i + 1))
        (x (i + 1) - u) - (γ / 2) * quadForm (A i) (x i - u)) =
        (γ / 2) * quadForm (A T) (x T - u) -
          (γ / 2) * quadForm (A 0) (x 0 - u) :=
      Finset.sum_range_sub
        (fun t => (γ / 2) * quadForm (A t) (x t - u)) T
    have hneg : ∑ t ∈ Finset.range T, ((γ / 2) * quadForm (A t) (x t - u) -
        (γ / 2) * quadForm (A (t + 1)) (x (t + 1) - u)) =
        ∑ t ∈ Finset.range T, -((γ / 2) * quadForm (A (t + 1))
          (x (t + 1) - u) - (γ / 2) * quadForm (A t) (x t - u)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hneg, Finset.sum_neg_distrib, hsub]
    ring
  have hconv : ∑ t ∈ Finset.range T, ((γ / 2) * (quadForm (A t) (x t - u) -
      quadForm (A (t + 1)) (x (t + 1) - u))) =
      ∑ t ∈ Finset.range T, ((γ / 2) * quadForm (A t) (x t - u) -
        (γ / 2) * quadForm (A (t + 1)) (x (t + 1) - u)) := by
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
  have hQ0 : quadForm (ε • (1 : Matrix ι ι ℝ)) (x 0 - u) =
      ε * (WithLp.ofLp (x 0 - u) ⬝ᵥ WithLp.ofLp (x 0 - u)) := by
    simp only [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hseedQ : (γ / 2) * quadForm (A 0) (x 0 - u) ≤ γ * ε * D ^ 2 / 2 := by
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
  have hTnn : (0 : ℝ) ≤ (γ / 2) * quadForm (A T) (x T - u) :=
    mul_nonneg (by positivity) (quadForm_nonneg (hA T).posSemidef _)
  have hfinal : (2 * γ)⁻¹ * ((Fintype.card ι : ℝ) *
      Real.log (1 + (T : ℝ) * G ^ 2 / ε)) =
      (Fintype.card ι : ℝ) / (2 * γ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) := by
    rw [div_eq_mul_inv]
    ring
  calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
      ≤ ((γ / 2) * quadForm (A 0) (x 0 - u) -
          (γ / 2) * quadForm (A T) (x T - u)) +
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
out. -/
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
