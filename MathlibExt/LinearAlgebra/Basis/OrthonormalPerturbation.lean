/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The distance from an orthonormal basis to dependence

The least possible maximum displacement of a basis vector that allows dependence is the inverse
square root of the dimension. At that distance a dependent family is obtained by projecting the
basis onto a hyperplane, with every basis vector displaced by the same amount.

## Main results

* `OrthonormalBasis.dependent_within_iff_projection`: classification at the closed threshold.
* `OrthonormalBasis.linearIndependent_of_norm_sub_lt_inv_sqrt_card`: the strict perturbation bound.
-/

public section

open Submodule Module

namespace OrthonormalBasis

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Dependent perturbations at the sharp orthonormal basis threshold.** Let $(b_i)$ be a real
or complex orthonormal basis of size $n>0$. A family $(v_i)$ is dependent and satisfies
$\|b_i-v_i\|\le 1/\sqrt n$ for every $i$ if and only if it is obtained by projecting the $b_i$
onto $w^\perp$ for a unit vector $w$ whose basis coordinates all have modulus $1/\sqrt n$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 6(b), p. 208](https://linear.axler.net/LADR4e.pdf#page=222), for existence of a
dependent perturbation at the threshold. The classification of all such families is derived here. -/
theorem dependent_within_iff_projection (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    (¬ LinearIndependent 𝕜 v ∧ ∀ i, ‖b i - v i‖ ≤ (√(Fintype.card ι : ℝ))⁻¹) ↔
      ∃ w : E, ‖w‖ = 1 ∧ ∀ i, ‖inner 𝕜 w (b i)‖ = (√(Fintype.card ι : ℝ))⁻¹ ∧
        v i = (𝕜 ∙ w)ᗮ.starProjection (b i) := by
  classical
  let : FiniteDimensional 𝕜 E := b.toBasis.finiteDimensional_of_finite
  let r := (√(Fintype.card ι : ℝ))⁻¹
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard := (finrank_eq_card_basis b.toBasis).symm
  let S := span 𝕜 (Set.range v)
  constructor
  · rintro ⟨hdep, hclose⟩
    have hS : S ≠ ⊤ := fun h ↦ hdep (linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hcard)
    let : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
    obtain ⟨z, hz, hz₀⟩ := exists_mem_ne_zero_of_ne_bot (orthogonal_eq_bot_iff.not.mpr hS)
    let w : E := (‖z‖⁻¹ : 𝕜) • z
    have hw : ‖w‖ = 1 := norm_smul_inv_norm hz₀
    have hv (i) : inner 𝕜 w (v i) = 0 :=
      inner_left_of_mem_orthogonal (subset_span (Set.mem_range_self i)) (Sᗮ.smul_mem _ hz)
    have hp (i) : (𝕜 ∙ w).starProjection (b i - v i) = inner 𝕜 w (b i) • w := by
      rw [starProjection_unit_singleton 𝕜 hw, inner_sub_right, hv, sub_zero]
    have hle (i) : ‖inner 𝕜 w (b i)‖ ≤ ‖b i - v i‖ := by
      simpa only [hp, norm_smul, hw, mul_one] using
        (𝕜 ∙ w).norm_starProjection_apply_le (b i - v i)
    have hsum : ∑ _ : ι, r ^ 2 = 1 := by
      simp [r, inv_pow, Real.sq_sqrt hn.le, hn.ne']
    have hflat (i) : ‖inner 𝕜 w (b i)‖ = r := by
      apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
      apply (Finset.sum_eq_sum_iff_of_le fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((hle j).trans (hclose j)) 2).mp _ i (Finset.mem_univ i)
      rw [b.sum_sq_norm_inner_left, hw, one_pow, hsum]
    refine ⟨w, hw, fun i ↦ ⟨hflat i, ?_⟩⟩
    have heq : ‖(𝕜 ∙ w).starProjection (b i - v i)‖ = ‖b i - v i‖ := by
      rw [hp, norm_smul, hw, mul_one]
      exact le_antisymm (hle i) ((hclose i).trans_eq (hflat i).symm)
    have hfix := starProjection_eq_self_iff.mpr (((𝕜 ∙ w).mem_iff_norm_starProjection _).mpr heq)
    rw [hp] at hfix
    rw [starProjection_orthogonal_val, starProjection_unit_singleton 𝕜 hw, hfix]
    abel
  · rintro ⟨w, hw, hv⟩
    constructor
    · intro hli
      have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
      have hle : span 𝕜 (Set.range v) ≤ (𝕜 ∙ w)ᗮ := by
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        rw [(hv i).2]
        exact starProjection_apply_mem _ _
      rw [hspan] at hle
      have hzero := (orthogonal_eq_top_iff _).mp (top_unique hle)
      have hw₀ : w = 0 := (span_singleton_eq_bot.mp hzero)
      simp [hw₀] at hw
    · intro i
      rw [(hv i).2, starProjection_orthogonal_val, sub_sub_cancel,
        starProjection_unit_singleton 𝕜 hw, norm_smul, hw, mul_one, (hv i).1]

/-- **Strict perturbations of an orthonormal basis preserve independence.** If each vector in a
real or complex orthonormal basis of size $n>0$ is moved by less than $1/\sqrt n$, the resulting
family is linearly independent.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 6(a), p. 208](https://linear.axler.net/LADR4e.pdf#page=222). -/
theorem linearIndependent_of_norm_sub_lt_inv_sqrt_card (b : OrthonormalBasis ι 𝕜 E) (v : ι → E)
    (h : ∀ i, ‖b i - v i‖ < (√(Fintype.card ι : ℝ))⁻¹) : LinearIndependent 𝕜 v := by
  by_contra hd
  obtain ⟨w, hw, hv⟩ := (b.dependent_within_iff_projection v).mp ⟨hd, fun i ↦ (h i).le⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := h i
  rw [(hv i).2, starProjection_orthogonal_val, sub_sub_cancel, starProjection_unit_singleton 𝕜 hw,
    norm_smul, hw, mul_one, (hv i).1] at hi
  exact hi.false

end OrthonormalBasis
