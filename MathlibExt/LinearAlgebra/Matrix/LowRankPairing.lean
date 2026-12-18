/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

/-!
# Pairing a matrix with a matrix of low rank

If `Δ = M Rᵀ` with `M` having `m` columns, and the matrix `E` satisfies
`‖Eᵀ u‖² ≤ T ‖u‖²` for every vector `u`, then `⟨E, Δ⟩_F ≤ √(m T) ‖Δ‖_F`: project the columns of
`Δ` onto an orthonormal basis of the column space of `M`, which has at most `m` vectors.
-/

@[expose] public section

open Matrix Finset

namespace MathlibExt.LinearAlgebra.Matrix

-- Through an orthonormal basis `b` of a subspace containing `z`, `⟨e, z⟩ = ∑_l ⟨b_l, z⟩ ⟨b_l, e⟩`.
private theorem inner_eq_sum_of_mem {n : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ S) (e : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) :
    inner ℝ e z = ∑ l, inner ℝ (b l : EuclideanSpace ℝ (Fin n)) z *
      inner ℝ (b l : EuclideanSpace ℝ (Fin n)) e := by
  have h := congrArg (fun v : S => inner ℝ e (v : EuclideanSpace ℝ (Fin n)))
    (b.sum_repr' ⟨z, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, real_inner_smul_right,
    Submodule.coe_inner] at h
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm e]

-- Parseval's identity in a subspace: `∑_l ⟨b_l, z⟩² = ‖z‖²` for an orthonormal basis `b` of a
-- subspace containing `z`.
private theorem sum_inner_sq_of_mem {n : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ S) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ S) : ∑ l, inner ℝ (b l : EuclideanSpace ℝ (Fin n)) z ^ 2 = ‖z‖ ^ 2 := by
  simpa [Submodule.coe_inner, sq_abs] using b.sum_sq_norm_inner_right ⟨z, hz⟩

theorem sum_mul_le_of_eq_mul_transpose {n p m : ℕ} (E Δ : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin p) (Fin m) ℝ) (hΔ : Δ = M * Rᵀ) {T : ℝ}
    (hT : 0 ≤ T) (hE : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * E i j) ^ 2 ≤ T * ∑ i, u i ^ 2) :
    ∑ i, ∑ j, E i j * Δ i j ≤ √(m * T) * √(∑ i, ∑ j, Δ i j ^ 2) := by
  -- `S` is the column space of `M`; it contains every column of `Δ` and has dimension at most `m`
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun k : Fin m => WithLp.toLp 2 fun i => M i k)
  have hz (j : Fin p) : (WithLp.toLp 2 fun i => Δ i j : EuclideanSpace ℝ (Fin n)) ∈ S := by
    have : (WithLp.toLp 2 fun i => Δ i j : EuclideanSpace ℝ (Fin n)) =
        ∑ k, R j k • WithLp.toLp 2 fun i => M i k := by
      ext i
      simp [hΔ, Matrix.mul_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hr : Module.finrank ℝ S ≤ m :=
    (finrank_range_le_card (R := ℝ) fun k : Fin m =>
      (WithLp.toLp 2 fun i => M i k : EuclideanSpace ℝ (Fin n))).trans_eq (Fintype.card_fin m)
  let b := stdOrthonormalBasis ℝ S
  -- the coordinates `c (j, l) = ⟨b_l, e_j⟩` and `a (j, l) = ⟨b_l, z_j⟩` of the columns `e_j` of
  -- `E` and `z_j` of `Δ`
  obtain ⟨c, hc⟩ : ∃ c : Fin p × Fin (Module.finrank ℝ S) → ℝ, ∀ x, c x =
      inner ℝ (b x.2 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 fun i => E i x.1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin p × Fin (Module.finrank ℝ S) → ℝ, ∀ x, a x =
      inner ℝ (b x.2 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 fun i => Δ i x.1) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∑ i, ∑ j, E i j * Δ i j = ∑ x, c x * a x := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, E i j * Δ i j
        = inner ℝ (WithLp.toLp 2 fun i => E i j : EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 fun i => Δ i j) := by
          simp [EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
      _ = _ := inner_eq_sum_of_mem b _ (hz j)
      _ = ∑ l, c (j, l) * a (j, l) := Finset.sum_congr rfl fun l _ => by rw [hc, ha, mul_comm]
  have hcT : ∑ x, c x ^ 2 ≤ m * T := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ l, ∑ j, c (j, l) ^ 2 ≤ ∑ _l : Fin (Module.finrank ℝ S), T := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h := hE fun i => (b l : EuclideanSpace ℝ (Fin n)) i
          have h1 : ∑ i, (b l : EuclideanSpace ℝ (Fin n)) i ^ 2 = 1 := by
            rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, b.norm_eq_one, one_pow]
          rw [h1, mul_one] at h
          refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h
          rw [hc]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      _ = Module.finrank ℝ S * T := by simp
      _ ≤ m * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hT
  have haΔ : ∑ x, a x ^ 2 = ∑ i, ∑ j, Δ i j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i j => Δ i j ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha]
    rw [sum_inner_sq_of_mem b (hz j), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, ∑ j, E i j * Δ i j = ∑ x, c x * a x := hsum
    _ ≤ √(∑ x, c x ^ 2) * √(∑ x, a x ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(m * T) * √(∑ i, ∑ j, Δ i j ^ 2) := by
      rw [haΔ]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcT) (Real.sqrt_nonneg _)

end MathlibExt.LinearAlgebra.Matrix
