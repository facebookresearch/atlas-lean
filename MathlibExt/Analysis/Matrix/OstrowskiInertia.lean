/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-!
# Ostrowski's quantitative form of the law of inertia

Pull the head and tail eigenspaces of a Hermitian form back through the congruence. Their
dimensions are unchanged, so Courant–Fischer compares the new ordered eigenvalue to the old
one times two squared stretches of unit vectors. Both stretches lie between the same squared
extreme singular values. For a negative eigenvalue, the order of the product bounds reverses.
-/

public section

namespace Matrix

open Finset Module
open MathlibExt.Analysis.InnerProductSpace.CourantFischer
open scoped InnerProductSpace

namespace OstrowskiInertia

-- Turn two witnesses for opposite inequalities into a single multiplier. In the zero case
-- the value being bounded must be zero; no division by that eigenvalue is permissible.
private lemma multiplier {lo hi a b u v : ℝ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (lower : a * u ≤ v) (upper : v ≤ b * u) :
    ∃ θ, lo ≤ θ ∧ θ ≤ hi ∧ v = θ * u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine ⟨v / u, (le_div_iff_of_neg hu).mpr ?_, (div_le_iff_of_neg hu).mpr ?_,
      (div_mul_cancel₀ v hu.ne).symm⟩
    · exact upper.trans (mul_le_mul_of_nonpos_right hb.1 hu.le)
    · exact (mul_le_mul_of_nonpos_right ha.2 hu.le).trans lower
  · simp only [mul_zero] at lower upper ⊢; exact ⟨a, ha.1, ha.2, le_antisymm upper lower⟩
  · refine ⟨v / u, (le_div_iff₀ hu).mpr ?_, (div_le_iff₀ hu).mpr ?_,
      (div_mul_cancel₀ v hu.ne').symm⟩
    · exact (mul_le_mul_of_nonneg_right ha.1 hu.le).trans lower
    · exact upper.trans (mul_le_mul_of_nonneg_right hb.2 hu.le)

-- In the right singular basis, the squared stretch of a unit vector is a weighted average
-- of the squared singular values, with squared coordinate moduli as its weights.
private lemma stretch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) {n : ℕ} (hn : finrank ℂ E = n)
    (x : E) (hx : ‖x‖ = 1) :
    T.singularValues (n - 1) ^ 2 ≤ ‖T x‖ ^ 2 ∧ ‖T x‖ ^ 2 ≤ T.singularValues 0 ^ 2 := by
  let h := T.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis hn
  let w (i : Fin n) := ‖inner ℂ (b i) x‖ ^ 2
  have sum : ∑ i, w i = 1 := by simpa [w, hx] using b.sum_sq_norm_inner_right x
  have form : ‖T x‖ ^ 2 = rayleighForm (T.adjoint ∘ₗ T) x := by
    change _ = (inner ℂ (T.adjoint (T x)) x).re
    rw [LinearMap.adjoint_inner_left]; exact @norm_sq_eq_re_inner ℂ _ _ _ _ (T x)
  rw [form, rayleighForm_eq_expansion h hn]
  change _ ≤ ∑ i, h.eigenvalues hn i * w i ∧ (∑ i, h.eigenvalues hn i * w i) ≤ _
  have bound (i : Fin n) : T.singularValues (n - 1) ^ 2 ≤ h.eigenvalues hn i ∧
      h.eigenvalues hn i ≤ T.singularValues 0 ^ 2 := by
    rw [← T.sq_singularValues_fin hn i]; constructor
    · exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (by omega)) _
    · exact pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (Nat.zero_le _)) _
  constructor
  · calc
      _ = ∑ i, T.singularValues (n - 1) ^ 2 * w i := by rw [← mul_sum, sum, mul_one]
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (bound i).1 (sq_nonneg _)
  · calc
      _ ≤ ∑ i, T.singularValues 0 ^ 2 * w i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (bound i).2 (sq_nonneg _)
      _ = _ := by rw [← mul_sum, sum, mul_one]

end OstrowskiInertia

open OstrowskiInertia in
/-- **Ostrowski's quantitative law of inertia.** For a complex Hermitian matrix $H$ and an
invertible matrix $S$, each ordered eigenvalue satisfies $\lambda_k(S^*HS)=\theta_k\lambda_k(H)$
with $\sigma_{\min}(S) ^ 2\le\theta_k\le\sigma_{\max}(S) ^ 2$. Eigenvalues are ordered decreasingly,
with multiplicity; $H$ may be indefinite or singular.

Source: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
2013, Theorem 4.5.9 (Ostrowski), which orders eigenvalues increasingly. The proof here applies
Courant–Fischer to pulled-back eigenspaces.

See also A. M. Ostrowski, *A Quantitative Formulation of Sylvester's Law of Inertia*,
Proc. Natl. Acad. Sci. USA 45 (1959), 740–744,
[DOI](https://doi.org/10.1073/pnas.45.5.740) (not read). -/
theorem IsHermitian.exists_eigenvalue_congruence_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (S : Matrix ι ι ℂ) (hS : IsUnit S)
    (k : Fin (Fintype.card ι)) :
    ∃ θ : ℝ, S.toEuclideanLin.singularValues (Fintype.card ι - 1) ^ 2 ≤ θ ∧
      θ ≤ S.toEuclideanLin.singularValues 0 ^ 2 ∧
      (isHermitian_conjTranspose_mul_mul S hH).eigenvalues₀ k = θ * hH.eigenvalues₀ k := by
  let E := EuclideanSpace ℂ ι
  let T := S.toEuclideanLin
  let K := Sᴴ * H * S
  let h := isSymmetric_toEuclideanLin_iff.mpr hH
  let g := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul S hH)
  let hn := finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)
  have inj : Function.Injective T := by
    intro x y eq; apply WithLp.ofLp_injective 2; apply (mulVec_injective_iff_isUnit.mpr hS)
    exact congrArg WithLp.ofLp eq
  let e := LinearEquiv.ofInjectiveEndo T inj
  have dim (W : Submodule ℂ E) : finrank ℂ (W.comap T) = finrank ℂ W := by
    change finrank ℂ (W.comap e.toLinearMap) = _
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have ray (x : E) : rayleighForm K.toEuclideanLin x = rayleighForm H.toEuclideanLin (T x) := by
    have act : K.toEuclideanLin x = T.adjoint (H.toEuclideanLin (T x)) := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      apply WithLp.ofLp_injective 2
      simp only [K, T, toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_assoc]
    unfold rayleighForm; rw [act, LinearMap.adjoint_inner_left]
  let U := Submodule.span ℂ (Set.range (headFamily h hn k.isLt))
  let W := Submodule.span ℂ (Set.range (tailFamily h hn k.isLt))
  obtain ⟨x, hx, nx, low⟩ := exists_unit_le_of_submodule g hn k.isLt (U.comap T)
    ((dim U).trans (finrank_span_headFamily h hn k.isLt))
  obtain ⟨y, hy, ny, high⟩ := exists_unit_ge_of_submodule g hn k.isLt (W.comap T)
    ((dim W).trans (finrank_span_tailFamily h hn k.isLt))
  change rayleighForm K.toEuclideanLin x ≤ _ at low
  change _ ≤ rayleighForm K.toEuclideanLin y at high
  rw [ray] at low high
  apply multiplier (stretch T hn x nx)
    (stretch T hn y ny)
  · rw [mul_comm]; exact (rayleighForm_ge_of_mem_head h hn k.isLt hx).trans low
  · rw [mul_comm]; exact high.trans (rayleighForm_le_of_mem_tail h hn k.isLt hy)

end Matrix
