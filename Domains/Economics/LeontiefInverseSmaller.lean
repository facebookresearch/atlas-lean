/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Domains.Economics.InputOutput.LeontiefNeumann

@[expose] public section

/-!
# Leontief inverse of a smaller input matrix

Let `α` and `β` be `n × n` real matrices with `0 ≤ β i j ≤ α i j` for all `i, j`. Let
`θ < 1` and `ε ≥ 0` satisfy, for every row `i`, `∑ j, α i j ≤ θ` and
`∑ j, (α i j - β i j) ≤ ε`. Then `1 - α` and `1 - β` are invertible, and with
`A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`, every row `i` satisfies
`∑ j, B i j ≥ ∑ j, A i j - ε / (1 - θ) ^ 2`
(`MathlibExt.Economics.LeontiefInverseSmallerWanted.leontiefInverseSmaller_rowSum_ge`).

`α` is entrywise nonnegative since `0 ≤ β ≤ α`, and its row sums are below `1` since
they are at most `θ < 1`. Since `β ≤ α` entrywise, the row sums of `β` are also at most
`θ`. Invertibility and entrywise nonnegativity of both inverses then follow from the
Neumann-series lemmas
`MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one` and
`MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one`. For either
input matrix `M` (that is, `α` or `β`), writing `(1 - M)⁻¹` for its Leontief inverse,
the inverse equation gives `(1 - M)⁻¹ = 1 + M * (1 - M)⁻¹`, hence each row sum of
`(1 - M)⁻¹` equals `1` plus a sum of row sums of `(1 - M)⁻¹` weighted by the nonnegative
entries of row `k` of `M`, whose total weight is at most `θ`; the maximal inverse row
sum `R` therefore satisfies `R ≤ 1 + θ * R`, i.e. `R ≤ 1 / (1 - θ)`. The difference
factors as `A - B = A * (α - β) * B`, and expanding the difference row sums and bounding
the inner sums by `ε` and the outer inverse row sums by `1 / (1 - θ)` gives the
`ε / (1 - θ) ^ 2` error term.

## Main results

* `MathlibExt.Economics.LeontiefInverseSmallerWanted.leontiefInverseSmaller_rowSum_ge`

## References

* D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica 88(1):33–82,
  2020, https://doi.org/10.3982/ECTA15899, Appendix A, Lemma A2 and its proof, within the
  proof of Theorem 6, pp. 74–75.
-/

namespace MathlibExt.Economics.LeontiefInverseSmallerWanted

open Matrix

/-- A row of the identity matrix sums to `1`. -/
private theorem sum_one_apply_eq_one (n : ℕ) (i : Fin n) :
    ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
  simp [Matrix.one_apply]

/-- Row sums of the Leontief inverse are bounded by `1 / (1 - θ)`: with `A = (1 - M)⁻¹`,
from `(1 - M) * A = 1` we get `A = 1 + M * A`, so each row sum of `A` is `1` plus the
row sums of `A` weighted by the nonnegative entries of row `k` of `M`, which total at
most `θ`, and the maximal row sum `R` satisfies `R ≤ 1 + θ * R`. -/
private theorem rowSum_inv_one_sub_le (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ θ) (hθ : θ < 1)
    (hU : IsUnit (1 - M)) (hN : ∀ i j, 0 ≤ (1 - M)⁻¹ i j) (i : Fin n) :
    ∑ j, (1 - M)⁻¹ i j ≤ 1 / (1 - θ) := by
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hmul : (1 - M) * (1 - M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hAeq : (1 - M)⁻¹ = 1 + M * (1 - M)⁻¹ := by
    have hsub : (1 - M)⁻¹ - M * (1 - M)⁻¹ = 1 := by
      have h := hmul
      rw [sub_mul, one_mul] at h
      exact h
    calc (1 - M)⁻¹ = ((1 - M)⁻¹ - M * (1 - M)⁻¹) + M * (1 - M)⁻¹ :=
          (sub_add_cancel _ _).symm
      _ = 1 + M * (1 - M)⁻¹ := by rw [hsub]
  have hrow_eq : ∀ k, ∑ j, (1 - M)⁻¹ k j
      = 1 + ∑ l, M k l * ∑ j, (1 - M)⁻¹ l j := by
    intro k
    have hentry : ∀ j, (1 - M)⁻¹ k j
        = (1 : Matrix (Fin n) (Fin n) ℝ) k j + (M * (1 - M)⁻¹) k j := by
      intro j
      nth_rewrite 1 [hAeq]
      exact Matrix.add_apply _ _ _ _
    calc ∑ j, (1 - M)⁻¹ k j
        = ∑ j, ((1 : Matrix (Fin n) (Fin n) ℝ) k j + (M * (1 - M)⁻¹) k j) :=
          Finset.sum_congr rfl (fun j _ => hentry j)
      _ = ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) k j + ∑ j, (M * (1 - M)⁻¹) k j :=
          Finset.sum_add_distrib
      _ = 1 + ∑ l, M k l * ∑ j, (1 - M)⁻¹ l j := by
          rw [sum_one_apply_eq_one]
          congr 1
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
  have hr_nonneg : ∀ k, 0 ≤ ∑ j, (1 - M)⁻¹ k j :=
    fun k => Finset.sum_nonneg fun j _ => hN k j
  obtain ⟨kstar, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => ∑ j, (1 - M)⁻¹ k j) ⟨i, Finset.mem_univ i⟩
  have hle : ∀ k, ∑ j, (1 - M)⁻¹ k j ≤ ∑ j, (1 - M)⁻¹ kstar j :=
    fun k => hmax k (Finset.mem_univ k)
  have hstep : ∑ j, (1 - M)⁻¹ kstar j ≤ 1 + θ * ∑ j, (1 - M)⁻¹ kstar j := by
    nth_rewrite 1 [hrow_eq kstar]
    have h1 : ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ l j
        ≤ ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ kstar j :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (hM0 kstar l)
    have h2 : ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ kstar j
        = (∑ l, M kstar l) * ∑ j, (1 - M)⁻¹ kstar j :=
      (Finset.sum_mul _ _ _).symm
    have h3 : (∑ l, M kstar l) * ∑ j, (1 - M)⁻¹ kstar j
        ≤ θ * ∑ j, (1 - M)⁻¹ kstar j :=
      mul_le_mul_of_nonneg_right (hrow kstar) (hr_nonneg kstar)
    have h4 : ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ l j
        ≤ θ * ∑ j, (1 - M)⁻¹ kstar j := by
      calc ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ l j
          ≤ ∑ l, M kstar l * ∑ j, (1 - M)⁻¹ kstar j := h1
        _ = (∑ l, M kstar l) * ∑ j, (1 - M)⁻¹ kstar j := h2
        _ ≤ θ * ∑ j, (1 - M)⁻¹ kstar j := h3
    exact add_le_add_right h4 1
  have hpos : 0 < 1 - θ := by linarith
  have hR : ∑ j, (1 - M)⁻¹ kstar j ≤ 1 / (1 - θ) := by
    rw [le_div_iff₀ hpos]
    have hexpand : (∑ j, (1 - M)⁻¹ kstar j) * (1 - θ)
        = ∑ j, (1 - M)⁻¹ kstar j - θ * ∑ j, (1 - M)⁻¹ kstar j := by ring
    rw [hexpand]
    linarith [hstep]
  exact le_trans (hle i) hR

/-- The difference of the Leontief inverses factors through the difference of the input
matrices: with `A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`,
`A - B = A * (α - β) * B`, since `α - β = (1 - β) - (1 - α)`. -/
private theorem sub_inv_eq (n : ℕ) (α β : Matrix (Fin n) (Fin n) ℝ)
    (hUα : IsUnit (1 - α)) (hUβ : IsUnit (1 - β)) :
    (1 - α)⁻¹ - (1 - β)⁻¹ = (1 - α)⁻¹ * (α - β) * (1 - β)⁻¹ := by
  have hdetα : IsUnit (1 - α).det := (Matrix.isUnit_iff_isUnit_det _).mp hUα
  have hdetβ : IsUnit (1 - β).det := (Matrix.isUnit_iff_isUnit_det _).mp hUβ
  have hα : (1 - α)⁻¹ * (1 - α) = 1 := Matrix.nonsing_inv_mul _ hdetα
  have hβ : (1 - β) * (1 - β)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetβ
  have hdiff : α - β = (1 - β) - (1 - α) := by abel
  rw [hdiff, mul_sub, sub_mul]
  rw [show (1 - α)⁻¹ * (1 - β) * (1 - β)⁻¹ = (1 - α)⁻¹ by
    rw [mul_assoc, hβ, mul_one]]
  rw [show (1 - α)⁻¹ * (1 - α) * (1 - β)⁻¹ = (1 - β)⁻¹ by
    rw [hα, one_mul]]

/-- **Leontief inverse of a smaller input matrix.** Let `α` and `β` be `n × n` real matrices
with `0 ≤ β i j ≤ α i j` for all `i, j`. Let `θ < 1` and `ε ≥ 0` satisfy, for every row `i`,
`∑ j, α i j ≤ θ` and `∑ j, (α i j - β i j) ≤ ε`. Then `1 - α` and `1 - β` are invertible,
and with `A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`, every row `i` satisfies
`∑ j, B i j ≥ ∑ j, A i j - ε / (1 - θ) ^ 2`.

The bounds are on row sums. In the cited application, row `i` indexes the producing industry and
column `j` its input supplier; `α i j` is the corresponding input elasticity.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899, Appendix A, Lemma A2 and its proof,
within the proof of Theorem 6, pp. 74–75. -/
public theorem leontiefInverseSmaller_rowSum_ge
    (n : ℕ) (α β : Matrix (Fin n) (Fin n) ℝ) (θ ε : ℝ)
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hle : ∀ i j, β i j ≤ α i j)
    (hθ : θ < 1)
    (hα : ∀ i, ∑ j, α i j ≤ θ)
    (hε : 0 ≤ ε)
    (hdiff : ∀ i, ∑ j, (α i j - β i j) ≤ ε) :
    IsUnit (1 - α) ∧ IsUnit (1 - β) ∧
      ∀ i, ∑ j, (1 - β)⁻¹ i j ≥ ∑ j, (1 - α)⁻¹ i j - ε / (1 - θ) ^ 2
    := by
  have hα0 : ∀ i j, 0 ≤ α i j := fun i j => le_trans (hβ0 i j) (hle i j)
  have hαlt : ∀ i, ∑ j, α i j < 1 := fun i => lt_of_le_of_lt (hα i) hθ
  have hβsum : ∀ i, ∑ j, β i j ≤ θ := fun i =>
    le_trans (Finset.sum_le_sum fun j _ => hle i j) (hα i)
  have hβlt : ∀ i, ∑ j, β i j < 1 := fun i => lt_of_le_of_lt (hβsum i) hθ
  have hUα : IsUnit (1 - α) :=
    MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one hα0 hαlt
  have hUβ : IsUnit (1 - β) :=
    MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one hβ0 hβlt
  have hNα : ∀ i j, 0 ≤ (1 - α)⁻¹ i j :=
    MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one hα0 hαlt
  have hNβ : ∀ i j, 0 ≤ (1 - β)⁻¹ i j :=
    MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one hβ0 hβlt
  have hboundα : ∀ k, ∑ j, (1 - α)⁻¹ k j ≤ 1 / (1 - θ) :=
    fun k => rowSum_inv_one_sub_le n α θ hα0 hα hθ hUα hNα k
  have hboundβ : ∀ k, ∑ j, (1 - β)⁻¹ k j ≤ 1 / (1 - θ) :=
    fun k => rowSum_inv_one_sub_le n β θ hβ0 hβsum hθ hUβ hNβ k
  refine ⟨hUα, hUβ, fun i => ?_⟩
  have hD0 : ∀ k l, 0 ≤ (α - β) k l := fun k l => sub_nonneg.mpr (hle k l)
  have hDsum : ∀ k, ∑ l, (α - β) k l ≤ ε := by
    intro k
    simpa using hdiff k
  have hpos : 0 < 1 - θ := by linarith
  have hSnonneg : 0 ≤ 1 / (1 - θ) := div_nonneg zero_le_one (le_of_lt hpos)
  have hid : (1 - α)⁻¹ - (1 - β)⁻¹ = (1 - α)⁻¹ * (α - β) * (1 - β)⁻¹ :=
    sub_inv_eq n α β hUα hUβ
  have hLHS : ∑ j, ((1 - α)⁻¹ - (1 - β)⁻¹) i j
      = ∑ j, (1 - α)⁻¹ i j - ∑ j, (1 - β)⁻¹ i j := by
    have hsub : ∀ j ∈ Finset.univ, ((1 - α)⁻¹ - (1 - β)⁻¹) i j
        = (1 - α)⁻¹ i j - (1 - β)⁻¹ i j := fun j _ => rfl
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
  have hexpand : ∀ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j
      = ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * (1 - β)⁻¹ l j := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply]
  have hinner_nonneg : ∀ l, 0 ≤ ∑ k, (1 - α)⁻¹ i k * (α - β) k l := by
    intro l
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hNα i k) (hD0 k l)
  have hswap : ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j
      = ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * ∑ j, (1 - β)⁻¹ l j := by
    rw [Finset.sum_congr rfl (fun j _ => hexpand j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (Finset.mul_sum _ _ _).symm
  have houter : ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * ∑ j, (1 - β)⁻¹ l j
      ≤ ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * (1 / (1 - θ)) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hboundβ l) (hinner_nonneg l)
  have hrearr : ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * (1 / (1 - θ))
      = ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
  have hmid : ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ)))
      ≤ ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ))) := by
    refine Finset.sum_le_sum fun k _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hNα i k)
    exact mul_le_mul_of_nonneg_right (hDsum k) hSnonneg
  have hfact : ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ)))
      = (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) :=
    (Finset.sum_mul _ _ _).symm
  have hclose : (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) ≤ ε / (1 - θ) ^ 2 := by
    have hleS : (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ)))
        ≤ (1 / (1 - θ)) * (ε * (1 / (1 - θ))) :=
      mul_le_mul_of_nonneg_right (hboundα i)
        (mul_nonneg hε hSnonneg)
    have heq : (1 / (1 - θ)) * (ε * (1 / (1 - θ))) = ε / (1 - θ) ^ 2 := by
      have hne : (1 - θ) ≠ 0 := ne_of_gt hpos
      field_simp
    rw [heq] at hleS
    exact hleS
  have hRHS : ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j ≤ ε / (1 - θ) ^ 2 := by
    calc ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j
        = ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * ∑ j, (1 - β)⁻¹ l j := hswap
      _ ≤ ∑ l, (∑ k, (1 - α)⁻¹ i k * (α - β) k l) * (1 / (1 - θ)) := houter
      _ = ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ))) := hrearr
      _ ≤ ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ))) := hmid
      _ = (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) := hfact
      _ ≤ ε / (1 - θ) ^ 2 := hclose
  have hmain : ∑ j, (1 - α)⁻¹ i j - ∑ j, (1 - β)⁻¹ i j ≤ ε / (1 - θ) ^ 2 := by
    rw [← hLHS, hid]
    exact hRHS
  linarith [hmain]

end MathlibExt.Economics.LeontiefInverseSmallerWanted
