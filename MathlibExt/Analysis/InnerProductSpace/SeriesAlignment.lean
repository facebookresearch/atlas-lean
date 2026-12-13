/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# Alignment of an absolutely convergent vector series

Weight each term's direction by its norm. A zero term has no weight, so its normalized value
does not affect the sums. All results use the vector sum and the sum of norms explicitly;
completeness of the ambient space is not needed once these sums exist.
-/

public section

open Set NormedSpace
open scoped RealInnerProductSpace

namespace InnerProductGeometry

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma weighted_sq (v u : E) (hu : ‖u‖ = 1) :
    ‖v‖ * ‖normalize v - u‖ ^ 2 = 2 * (‖v‖ - ⟪u, v⟫) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h : ‖v‖ * ⟪u, normalize v⟫ = ⟪u, v⟫ := by
    rw [← real_inner_smul_right, norm_smul_normalize]
  rw [norm_sub_sq_real, norm_normalize hv, hu, real_inner_comm u]
  linarith only [h]

private theorem raw_loss {x : ι → E} {s : E} {M : ℝ} (hx : HasSum x s)
    (hM : HasSum (fun i ↦ ‖x i‖) M) {u : E} (hu : ‖u‖ = 1) :
    HasSum (fun i ↦ ‖x i‖ * ‖normalize (x i) - u‖ ^ 2) (2 * (M - ⟪u, s⟫)) :=
  ((hM.sub ((innerSL ℝ u).hasSum hx)).mul_left 2).congr_fun (fun i ↦ weighted_sq (x i) u hu)

/-- **Alignment loss of a vector series in any unit direction.**
Let $s=\sum_i x_i$ and $M=\sum_i\|x_i\|$ in a real inner product space. Write $v^\circ$
for $v/\|v\|$ when $v\ne0$ and for zero otherwise. For each unit $u$, the series of
$\|x_i\|\,\|x_i^\circ-u\|^2$ sums to $2(M-\|s\|)+\|s\|\,\|s^\circ-u\|^2$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.10, p. 98,
https://www.jirka.org/ra/, asks for the triangle inequality for a real series, not an
identity measuring directional misalignment. -/
theorem hasSum_series_alignment_loss {x : ι → E} {s : E} {M : ℝ} (hx : HasSum x s)
    (hM : HasSum (fun i ↦ ‖x i‖) M) {u : E} (hu : ‖u‖ = 1) :
    HasSum (fun i ↦ ‖x i‖ * ‖normalize (x i) - u‖ ^ 2)
      (2 * (M - ‖s‖) + ‖s‖ * ‖normalize s - u‖ ^ 2) := by
  rw [weighted_sq _ _ hu, show 2 * (M - ‖s‖) + 2 * (‖s‖ - ⟪u, s⟫) =
    2 * (M - ⟪u, s⟫) by ring]
  exact raw_loss hx hM hu

/-- **Minimum squared alignment loss and all minimizing directions.**
For an absolutely convergent family with sum $s$ and total norm $M$ in a nontrivial real
inner product space, the least norm-weighted sum of squared distances from the term
directions to a unit vector is $2(M-\|s\|)$. If $s=0$ every unit direction minimizes the
loss; otherwise the unique minimizing direction is $s/\|s\|$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.10, p. 98,
https://www.jirka.org/ra/, bounds the absolute value of a real series sum and does not ask
for a minimization over directions. -/
theorem isLeast_series_alignment_loss [Nontrivial E] {x : ι → E} {s : E} {M : ℝ}
    (hx : HasSum x s) (hM : HasSum (fun i ↦ ‖x i‖) M) :
    IsLeast {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ (∑' i, ‖x i‖ * ‖normalize (x i) - u‖ ^ 2) = r}
      (2 * (M - ‖s‖)) ∧
    ∀ u : E, ‖u‖ = 1 → ((∑' i, ‖x i‖ * ‖normalize (x i) - u‖ ^ 2) = 2 * (M - ‖s‖) ↔
      s = 0 ∨ u = normalize s) := by
  have eqv (u : E) (hu : ‖u‖ = 1) := (hasSum_series_alignment_loss hx hM hu).tsum_eq
  have crit (u : E) (hu : ‖u‖ = 1) : (∑' i, ‖x i‖ * ‖normalize (x i) - u‖ ^ 2) =
      2 * (M - ‖s‖) ↔ s = 0 ∨ u = normalize s := by
    rw [eqv u hu, add_eq_left, mul_eq_zero]
    simp [sub_eq_zero, eq_comm (a := u)]
  refine ⟨⟨?_, ?_⟩, crit⟩
  · rcases eq_or_ne s 0 with h | h
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨normalize v, norm_normalize hv, (crit _ (norm_normalize hv)).mpr (Or.inl h)⟩
    · exact ⟨normalize s, norm_normalize h, (crit _ (norm_normalize h)).mpr (Or.inr rfl)⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [eqv _ hu]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (sq_nonneg _))

/-- **Pairwise directional dispersion of a vector series.**
Let $s$ be the sum of a family of vectors in a real inner product space, and $M$ the sum of
their norms. The iterated sum over ordered pairs $(i,j)$ of $\|x_i\|\|x_j\|$ times the
squared distance between their normalized directions equals $2(M^2-\|s\|^2)$.
Zero terms contribute zero weight.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.10, p. 98,
https://www.jirka.org/ra/, asks for the ordinary series triangle inequality rather than a
formula for pairwise directional dispersion. -/
theorem hasSum_pairwise_series_dispersion {x : ι → E} {s : E} {M : ℝ} (hx : HasSum x s)
    (hM : HasSum (fun i ↦ ‖x i‖) M) :
    HasSum (fun i ↦ ∑' j, ‖x i‖ * ‖x j‖ * ‖normalize (x j) - normalize (x i)‖ ^ 2)
      (2 * (M ^ 2 - ‖s‖ ^ 2)) := by
  have rows (i : ι) : (∑' j, ‖x i‖ * ‖x j‖ * ‖normalize (x j) - normalize (x i)‖ ^ 2) =
      2 * (M * ‖x i‖ - ⟪s, x i⟫) := by
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    have h₁ := ((raw_loss hx hM (norm_normalize h)).mul_left ‖x i‖).tsum_eq
    have h₂ : ‖x i‖ * ⟪normalize (x i), s⟫ = ⟪s, x i⟫ := by
      rw [← real_inner_smul_left, norm_smul_normalize, real_inner_comm]
    simp only [← mul_assoc] at h₁
    rw [h₁]; linarith only [h₂]
  have h := (((hM.mul_left M).sub ((innerSL ℝ s).hasSum hx)).mul_left 2)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, ← pow_two] at h
  exact h.congr_fun rows

end InnerProductGeometry
