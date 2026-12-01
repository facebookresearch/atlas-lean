/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Generalized projections in matrix quadratic forms

This module provides the generic quadratic-form projection API used by the
Online Newton Step analysis: the generalized-projection predicate for the
quadratic form of a matrix (`Matrix.toQuadraticForm'`), existence of a
generalized projection onto a compact nonempty set, and the one-comparator
non-expansiveness inequality for positive semidefinite matrices over convex
sets.

## Main results

* `IsGenProj`: generalized projection onto a set.
* `exists_isGenProj`: existence of a generalized projection.
* `quadForm_le_of_isGenProj`: generalized-projection non-expansiveness.
-/

@[expose] public section

open scoped InnerProductSpace
open scoped Matrix

namespace MathlibExt.Analysis.Convex.GeneralizedProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toQuadraticForm'_apply (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- Generalized projection of `y` onto `K`: a point `x ∈ K` minimizing the
quadratic objective to `y` over `K`. No definiteness hypothesis on `A`. -/
def IsGenProj (K : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (y x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ K ∧ ∀ z ∈ K, Matrix.toQuadraticForm' A (WithLp.ofLp (x - y)) ≤
    Matrix.toQuadraticForm' A (WithLp.ofLp (z - y))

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
  have hcont : Continuous fun z : EuclideanSpace ℝ ι =>
      Matrix.toQuadraticForm' A (WithLp.ofLp (z - y)) := by
    simp only [toQuadraticForm'_apply]
    exact hpoly.comp hO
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

/-- Generalized-projection non-expansiveness: the projected point is no further
from any `u ∈ K` than the unprojected point, when `A` is positive semidefinite
and `K` is convex. -/
theorem quadForm_le_of_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {y x u : EuclideanSpace ℝ ι} (hA : A.PosSemidef) (hK : Convex ℝ K)
    (h : IsGenProj K A y x) (hu : u ∈ K) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (x - u)) ≤
      Matrix.toQuadraticForm' A (WithLp.ofLp (y - u)) := by
  obtain ⟨hxK, hmin⟩ := h
  have hT : Aᵀ = A := transpose_eq_of_posSemidef hA
  set d : EuclideanSpace ℝ ι := x - y with hd
  set e : EuclideanSpace ℝ ι := u - x with he
  set C : ℝ := WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp e) with hC
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (0 : ℝ) ≤ 2 * t * C + t ^ 2 *
        Matrix.toQuadraticForm' A (WithLp.ofLp e) := by
    intro t ht0 ht1
    have hxt : (1 - t) • x + t • u ∈ K :=
      hK hxK hu (by linarith) ht0 (by linarith)
    have hle := hmin _ hxt
    have hdecomp : (1 - t) • x + t • u - y = d + t • e := by
      rw [hd, he]
      module
    rw [hdecomp] at hle
    have hexp := quadForm_add A hT d (t • e)
    have hsm : Matrix.toQuadraticForm' A (WithLp.ofLp (t • e)) =
        t ^ 2 * Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
      quadForm_smul A t e
    have hcross : WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp (t • e)) = t * C := by
      rw [hC, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [hexp, hcross, hsm] at hle
    linarith
  have hCnn : 0 ≤ C := by
    by_contra hneg
    have hneg : C < 0 := lt_of_not_ge hneg
    by_cases hQ : Matrix.toQuadraticForm' A (WithLp.ofLp e) ≤ 0
    · have h1 := hseg 1 zero_le_one le_rfl
      linarith
    · have hQ : 0 < Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
        lt_of_not_ge hQ
      have hQne : Matrix.toQuadraticForm' A (WithLp.ofLp e) ≠ 0 := ne_of_gt hQ
      set t₀ : ℝ := min 1 (-C / Matrix.toQuadraticForm' A (WithLp.ofLp e))
      have hC' : 0 < -C := neg_pos.mpr hneg
      have ht0 : 0 < t₀ := lt_min (by norm_num) (div_pos hC' hQ)
      have ht1 : t₀ ≤ 1 := min_le_left _ _
      have htQ : t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e) ≤ -C := by
        calc t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e)
            ≤ (-C / Matrix.toQuadraticForm' A (WithLp.ofLp e)) *
              Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
          _ = -C := by field_simp
      have h2 := hseg t₀ ht0.le ht1
      have h3 : t₀ * (t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e)) ≤
          t₀ * (-C) :=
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
  have hqnn : 0 ≤ Matrix.toQuadraticForm' A (WithLp.ofLp (x - y)) :=
    quadForm_nonneg hA _
  linarith

end MathlibExt.Analysis.Convex.GeneralizedProjection
