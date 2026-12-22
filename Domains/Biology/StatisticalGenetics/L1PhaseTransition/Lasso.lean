/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.L1PhaseTransition.Recovery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lasso normalization and coordinate optimality -/

open Filter Matrix Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.L1PhaseTransition

/-- Lasso loss on the original measurement scale. The factor `1/2` is before the
squared loss, and the penalty parameter multiplies the sum of absolute coefficients.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10) and Theorem 1.2](https://arxiv.org/abs/1011.3854v3). -/
noncomputable def loss {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x : Fin p → ℝ) : ℝ :=
  (∑ i, (y i - (A *ᵥ x) i) ^ 2) / 2 + lam * ∑ j, |x j|

/-- A global minimizer; the definition makes no assertion of uniqueness.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10)](https://arxiv.org/abs/1011.3854v3). -/
def IsLassoMinimizer {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x : Fin p → ℝ) : Prop := ∀ z, loss A y lam x ≤ loss A y lam z

/-- Coordinate score `Aᵀ(y-Ax)`, the negative gradient of the half-squared residual loss.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10) and Section 3](https://arxiv.org/abs/1011.3854v3). -/
def residualScore {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (x : Fin p → ℝ) : Fin p → ℝ := Aᵀ *ᵥ (y - A *ᵥ x)

/-- The Lasso KKT condition: on a nonzero coordinate the score is `lam` times its
sign; on a zero coordinate the score is in the closed interval `[-lam,lam]`.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10) and Section 3](https://arxiv.org/abs/1011.3854v3). -/
def CoordinateKKT {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x : Fin p → ℝ) : Prop :=
  ∀ j, if x j = 0 then |residualScore A y x j| ≤ lam
    else residualScore A y x j = lam * signOf (x j)

private theorem score_sum {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (x h : Fin p → ℝ) :
    (∑ i, (y i - (A *ᵥ x) i) * (A *ᵥ h) i) = ∑ j, residualScore A y x j * h j := by
  have he := Matrix.dotProduct_transpose_mulVec (A := A) (x := h) (y := y - A *ᵥ x)
  simpa [dotProduct, residualScore, Pi.sub_apply, mul_comm] using he.symm

/-- Exact Lasso loss change at any real step size. The linear quadratic-loss term
contains the residual score, while the remaining quadratic term is nonnegative.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10) and Section 3](https://arxiv.org/abs/1011.3854v3).

This is the direct squared-residual expansion. -/
theorem loss_increment {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x h : Fin p → ℝ) (t : ℝ) :
    loss A y lam (x + t • h) - loss A y lam x =
      t ^ 2 * (∑ i, (A *ᵥ h) i ^ 2) / 2 - t * (∑ j, residualScore A y x j * h j) +
        lam * ((∑ j, |x j + t * h j|) - ∑ j, |x j|) := by
  have he (i : Fin n) : (y i - (A *ᵥ (x + t • h)) i) ^ 2 =
      (y i - (A *ᵥ x) i) ^ 2 + t ^ 2 * (A *ᵥ h) i ^ 2 -
        2 * t * ((y i - (A *ᵥ x) i) * (A *ᵥ h) i) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold loss
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, score_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem optimal_slope {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam : ℝ} {x : Fin p → ℝ} (hx : IsLassoMinimizer A y lam x) (h : Fin p → ℝ) :
    (∑ j, residualScore A y x j * h j) ≤ lam * l1Slope x h := by
  by_contra! hn
  let c := lam * l1Slope x h - ∑ j, residualScore A y x j * h j
  let q := (∑ i, (A *ᵥ h) i ^ 2) / 2
  have hc : c < 0 := sub_neg.mpr hn
  have ho : ContinuousAt (fun t : ℝ => c + t * q) 0 := by fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), c + t * q < 0 :=
    ho.eventually_lt continuousAt_const (by simpa using hc)
  obtain ⟨t, ht, ha, hb⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((l1Slope_eventually x h).and (eventually_nhdsWithin_of_eventually_nhds he))).exists
  have hu := sub_nonneg.mpr (hx (x + t • h))
  rw [loss_increment, ha] at hu
  have hEq : t ^ 2 * (∑ i, (A *ᵥ h) i ^ 2) / 2 - t * (∑ j, residualScore A y x j * h j) +
      lam * (t * l1Slope x h) = t * (c + t * q) := by
    unfold c q
    ring
  rw [hEq] at hu
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (show 0 < t from ht) hb)) hu

private theorem slope_one_coordinate {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {lam : ℝ} {x : Fin p → ℝ} (hx : IsLassoMinimizer A y lam x)
    (j : Fin p) (c : ℝ) : residualScore A y x j * c ≤ lam * absSlope (x j) c := by
  let h : Fin p → ℝ := fun i => if i = j then c else 0
  have he := optimal_slope hx h
  have hL : (∑ i, residualScore A y x i * h i) = residualScore A y x j * c := by
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro i _ hi; simp [h, hi]
    · simp
  have hR : l1Slope x h = absSlope (x j) c := by
    unfold l1Slope
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro i _ hi; simp [h, hi, absSlope]
    · simp
  rwa [hL, hR] at he

/-- For a nonnegative penalty, the coordinate KKT conditions are necessary and
sufficient for a global Lasso minimum. This does not imply unique coefficients.

Source: Candès and Plan, [arXiv:1011.3854v3, Eq. (1.10) and Section 3](https://arxiv.org/abs/1011.3854v3).

Necessity uses the two one-sided coordinate increments. Sufficiency sums the supporting
inequalities and adds the nonnegative quadratic remainder. -/
theorem isLassoMinimizer_iff_kkt {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x : Fin p → ℝ) (hlam : 0 ≤ lam) :
    IsLassoMinimizer A y lam x ↔ CoordinateKKT A y lam x := by
  constructor
  · intro hx j
    have hp := slope_one_coordinate hx j 1
    have hn := slope_one_coordinate hx j (-1)
    by_cases h : x j = 0
    · rw [ite_eq_left h, abs_le]
      have h₁ : residualScore A y x j ≤ lam := by simpa [absSlope, h] using hp
      have h₂ : -(residualScore A y x j) ≤ lam := by simpa [absSlope, h] using hn
      exact ⟨by linarith, h₁⟩
    · rw [ite_eq_right h]
      have h₁ : residualScore A y x j ≤ lam * signOf (x j) := by
        simpa [absSlope, h] using hp
      have h₂ : -(residualScore A y x j) ≤ -(lam * signOf (x j)) := by
        simpa [absSlope, h] using hn
      exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)
  · intro hk z
    let h := z - x
    have hz : x + (1 : ℝ) • h = z := by
      simp [h]
    have hpt (j : Fin p) : residualScore A y x j * h j ≤
        lam * (|x j + h j| - |x j|) := by
      have hs := hk j
      apply le_trans _ (mul_le_mul_of_nonneg_left (absSlope_le_increment (x j) (h j)) hlam)
      by_cases he : x j = 0
      · rw [ite_eq_left he] at hs
        rw [absSlope, ite_eq_left he]
        calc
          _ ≤ |residualScore A y x j * h j| := le_abs_self _
          _ = |residualScore A y x j| * |h j| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      · rw [ite_eq_right he] at hs
        rw [hs, absSlope, ite_eq_right he]
        exact le_of_eq (mul_assoc _ _ _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    apply sub_nonneg.mp
    rw [← hz, loss_increment]
    simp only [one_pow, one_mul]
    have hQ : 0 ≤ (∑ i, (A *ᵥ h) i ^ 2) / 2 := by positivity
    linarith

/-- Dividing design and response by `sqrt(n)` and the original penalty by `n` divides
the entire objective by `n`. The minimizers therefore do not change.

Source: Candès and Plan, [arXiv:1011.3854v3, §1.4 and Eq. (1.10)](https://arxiv.org/abs/1011.3854v3).

The equality follows by factoring the squared common multiplier out of the loss. -/
theorem loss_smul {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam c : ℝ) (x : Fin p → ℝ) :
    loss (c • A) (c • y) (c ^ 2 * lam) x = c ^ 2 * loss A y lam x := by
  unfold loss
  rw [Matrix.smul_mulVec]
  have he (i : Fin n) : ((c • y) i - (c • (A *ᵥ x)) i) ^ 2 =
      c ^ 2 * (y i - (A *ᵥ x) i) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [he, ← Finset.mul_sum]
  ring

/-- Positive-scale equivalence of the original and rescaled Lasso minimizer sets.

Source: Candès and Plan, [arXiv:1011.3854v3, §1.4 and Eq. (1.10)](https://arxiv.org/abs/1011.3854v3).

A positive multiplier preserves and reflects the order of objective values. -/
theorem minimizer_smul_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (x : Fin p → ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsLassoMinimizer (c • A) (c • y) (c ^ 2 * lam) x ↔ IsLassoMinimizer A y lam x := by
  simp only [IsLassoMinimizer, loss_smul, mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hc)]

end Domains.Biology.StatisticalGenetics.L1PhaseTransition
