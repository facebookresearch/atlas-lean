/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# A norm determinant bound for contractions

Let `g : W → F` be a linear contraction between finite-dimensional real inner product spaces,
and suppose that on a subspace `W'` of codimension at most `N` it contracts squared norms by a
factor `c ∈ [0, 1]`. Then `(normDet g)² ≤ c ^ (dim W - N)`: at most `N` eigenvalues of `g* g`
exceed `c` (by the min-max principle), and all of them are at most `1`. This is the determinant
step in B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*, J. Amer.
Math. Soc. 23 (2010), 815–829, §3.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Module

/-- **Norm determinant of a contraction.** Let `g : W →ₗ[ℝ] F` be a linear map between
finite-dimensional real inner product spaces with `‖g w‖ ≤ ‖w‖` for all `w`, let `0 ≤ c ≤ 1`, and
let `W'` be a subspace with `dim W ≤ dim W' + N` such that `‖g w‖² ≤ c ‖w‖²` for `w ∈ W'`. Then
`(normDet g)² ≤ c ^ (dim W - N)`. -/
theorem normDet_sq_le_pow {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : W →ₗ[ℝ] F) (hg : ∀ w, ‖g w‖ ≤ ‖w‖) (W' : Submodule ℝ W) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hW' : ∀ w ∈ W', ‖g w‖ ^ 2 ≤ c * ‖w‖ ^ 2) {N : ℕ}
    (hN : finrank ℝ W ≤ finrank ℝ W' + N) :
    g.normDet ^ 2 ≤ c ^ (finrank ℝ W - N) := by
  classical
  set n := finrank ℝ W with hn
  have hS : (g.adjoint ∘ₗ g).IsSymmetric := g.isSymmetric_adjoint_comp_self
  set e := hS.eigenvectorBasis hn.symm
  set μ := hS.eigenvalues hn.symm
  -- the quadratic form `‖g w‖²` and the norm in eigencoordinates
  have hnorm : ∀ w : W, ‖w‖ ^ 2 = ∑ i, e.repr w i ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.repr_apply_apply, real_inner_comm, sq]
  have hgw : ∀ w : W, ‖g w‖ ^ 2 = ∑ i, μ i * e.repr w i ^ 2 := by
    intro w
    have h1 : ‖g w‖ ^ 2 = inner ℝ ((g.adjoint ∘ₗ g) w) w := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [h1, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← e.repr_apply_apply, ← e.repr_apply_apply,
      hS.eigenvectorBasis_apply_self_apply, sq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hμ : ∀ i, μ i = ‖g (e i)‖ ^ 2 := by
    intro i
    rw [hgw, e.repr_self]
    simp
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (hμ i).symm ▸ sq_nonneg _
  have hμ1 : ∀ i, μ i ≤ 1 := by
    intro i
    rw [hμ i]
    have := hg (e i)
    rw [e.norm_eq_one] at this
    nlinarith [norm_nonneg (g (e i))]
  set A := Finset.univ.filter (fun i => c < μ i)
  set B := Finset.univ.filter (fun i => ¬ c < μ i)
  have hAB : A.card + B.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c < μ i)
    simpa [A, B] using this
  have hA : A.card ≤ N := by
    by_contra hlt
    push Not at hlt
    let φ : W' →ₗ[ℝ] (B → ℝ) :=
      { toFun := fun w i => e.repr (w : W) i
        map_add' := fun x y => by ext i; simp
        map_smul' := fun r x => by ext i; simp }
    have hlt' : finrank ℝ (B → ℝ) < finrank ℝ W' := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) hlt')
    have hB : ∀ i ∈ B, e.repr (w : W) i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hwker) ⟨i, hi⟩
    have hw0' : (w : W) ≠ 0 := by simpa using hw0
    obtain ⟨j, hj⟩ : ∃ j, e.repr (w : W) j ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0'
      have : e.repr (w : W) = 0 := by ext j; simp [h j]
      simpa using this
    have hjA : c < μ j := by
      by_contra hjB
      exact hj (hB j (by simpa [B] using hjB))
    have hlt2 : c * ‖(w : W)‖ ^ 2 < ‖g w‖ ^ 2 := by
      rw [hnorm, hgw, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hi : c < μ i
        · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
        · rw [hB i (by simpa [B] using hi)]
          simp
      · exact mul_lt_mul_of_pos_right hjA (by positivity)
    exact absurd (hW' w w.2) (not_le.mpr hlt2)
  have hdet : g.normDet ^ 2 = ∏ i, μ i := by
    have h := g.normDet_sq (𝕜 := ℝ)
    rw [hS.det_eq_prod_eigenvalues hn.symm] at h
    simpa using h
  rw [hdet, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c < μ i)]
  calc (∏ i ∈ A, μ i) * ∏ i ∈ B, μ i ≤ 1 * c ^ B.card := by
        apply mul_le_mul
        · exact Finset.prod_le_one₀ (fun i _ => hμ0 i) (fun i _ => hμ1 i)
        · rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun i _ => hμ0 i) (fun i hi => by
            simpa [B] using (Finset.mem_filter.mp hi).2)
        · exact Finset.prod_nonneg fun i _ => hμ0 i
        · norm_num
    _ = c ^ B.card := one_mul _
    _ ≤ c ^ (n - N) := pow_le_pow_of_le_one hc0 hc1 (by omega)

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic
