/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumberDecay
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The condition number of a shifted symmetric conference matrix -/

public section

namespace Matrix.SignConditionNumber

open Module.End Unitary

private lemma gram_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℝ (Aᴴ * A) = Set.range (fun i : Fin n ↦ (toEuclideanLin A).singularValues i ^ 2) := by
  let T := toEuclideanLin A
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [← Matrix.spectrum_toLpLin 2, Matrix.toLpLin_mul_same]
  change spectrum ℝ (toEuclideanLin Aᴴ ∘ₗ T) = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  ext z
  rw [← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq hd hz
    exact ⟨i, (T.sq_singularValues_fin hd i).trans hi⟩
  · rintro ⟨i, rfl⟩
    apply T.hasEigenvalue_adjoint_comp_self_sq_singularValues
    rw [hd]; exact i.isLt

private lemma conference_eigenvalues {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsSymmetricConference C) (hH : C.IsHermitian) {r : ℝ} (hr : 0 < r)
    (hr2 : r ^ 2 = (n : ℝ) - 1) :
    (∀ i, hH.eigenvalues i = r ∨ hH.eigenvalues i = -r) ∧
      (∃ i, hH.eigenvalues i = r) ∧ ∃ i, hH.eigenvalues i = -r := by
  have hCC : C * C = ((n : ℝ) - 1) • 1 := by simpa only [hC.2.1] using hC.2.2.2.2
  let U := (conjStarAlgAut ℝ _ hH.eigenvectorUnitary).toAlgEquiv
  have hdiag : U (diagonal hH.eigenvalues) = C := by simpa [U] using hH.spectral_theorem.symm
  have hdiagSq : diagonal hH.eigenvalues * diagonal hH.eigenvalues = ((n : ℝ) - 1) • 1 := by
    apply U.injective
    rw [map_mul, hdiag, map_smul, map_one, hCC]
  -- Squaring restricts the spectrum to two values; trace zero forces both to occur.
  have he (i : Fin n) : hH.eigenvalues i = r ∨ hH.eigenvalues i = -r := by
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hdiagSq
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply,
      one_apply_eq, smul_eq_mul, mul_one] at hi
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith [hi] : hH.eigenvalues i ^ 2 = r ^ 2)
  have ht : ∑ i, hH.eigenvalues i = 0 := by
    have := hH.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Matrix.diag, hC.2.2.1] using this.symm
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hC.1
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨he, ?_, ?_⟩
  · by_contra! hnopos
    apply (ne_of_lt (Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty)) ht
    rw [(he i).resolve_left (hnopos i)]; linarith
  · by_contra! hnoneg
    apply (ne_of_gt (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)) ht
    rw [(he i).resolve_right (hnoneg i)]; exact hr

/-- **Condition number of a symmetric conference matrix plus the identity.**
If $C$ is a real symmetric conference matrix of order $n\ge 2$, the spectral condition number of
$C+I$ is $(\sqrt{n-1}+1)/(\sqrt{n-1}-1)$. At order two this extended quotient is infinite.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, preprint [arXiv:2511.14653v2](https://arxiv.org/pdf/2511.14653v2), §4, Lemma 10 and
its proof, pp. 6–7. The order-two value follows here from the formula and the singular-matrix
convention in §1, p. 1; it is not a separate assertion of the lemma. -/
theorem IsSymmetricConference.conditionNumber_add_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsSymmetricConference C) :
    conditionNumber (C + 1) = ENNReal.ofReal (Real.sqrt ((n : ℝ) - 1) + 1) /
      ENNReal.ofReal (Real.sqrt ((n : ℝ) - 1) - 1) := by
  let r := Real.sqrt ((n : ℝ) - 1)
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hC.1
  have hr2 : r ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hr : 1 ≤ r := by nlinarith [Real.sqrt_nonneg ((n : ℝ) - 1)]
  have hH : C.IsHermitian := by simpa [Matrix.IsHermitian] using hC.2.1
  obtain ⟨he, ⟨iPos, hPos⟩, ⟨iNeg, hNeg⟩⟩ := conference_eigenvalues hC hH (by linarith : 0 < r) hr2
  let U := (conjStarAlgAut ℝ _ hH.eigenvectorUnitary).toAlgEquiv
  have hd : U (diagonal hH.eigenvalues) = C := by simpa [U] using hH.spectral_theorem.symm
  have hg : (C + 1)ᴴ * (C + 1) = U (diagonal fun i ↦ (hH.eigenvalues i + 1) ^ 2) := by
    have hd' : diagonal (fun i ↦ hH.eigenvalues i + 1) = diagonal hH.eigenvalues + 1 := by
      rw [← diagonal_one, ← diagonal_add]
    rw [show diagonal (fun i ↦ (hH.eigenvalues i + 1) ^ 2) =
        diagonal (fun i ↦ hH.eigenvalues i + 1) * diagonal (fun i ↦ hH.eigenvalues i + 1) by
          simp only [diagonal_mul_diagonal, sq], hd', map_mul, map_add, map_one, hd,
      conjTranspose_add, conjTranspose_one, hH.eq]
  -- The Gram spectrum gives all squared singular values, including a possible zero.
  let T := toEuclideanLin (C + 1)
  have hrange : Set.range (fun i : Fin n ↦ T.singularValues i ^ 2) =
      Set.range (fun i ↦ (hH.eigenvalues i + 1) ^ 2) := by
    rw [← gram_spectrum, hg, AlgEquiv.spectrum_eq U]
    simp
  have heq (i : Fin n) : T.singularValues i = r + 1 ∨ T.singularValues i = r - 1 := by
    obtain ⟨j, hj⟩ := hrange.le ⟨i, rfl⟩
    dsimp only at hj
    rcases he j with h | h <;> rw [h] at hj
    · left; nlinarith [T.singularValues_nonneg i]
    · right; nlinarith [T.singularValues_nonneg i]
  have hzero : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hC.1
  let hi : Fin n := ⟨0, hzero⟩
  let lo : Fin n := ⟨n - 1, by omega⟩
  have hmax : T.singularValues 0 = r + 1 := by
    obtain ⟨k, hk⟩ := hrange.ge ⟨iPos, rfl⟩
    dsimp only at hk
    have hx : T.singularValues k = r + 1 := (sq_eq_sq₀ (T.singularValues_nonneg _) (by linarith)).mp
      (by simpa [hPos] using hk)
    exact (heq hi).resolve_right (fun h ↦ by
      have hm := T.singularValues_antitone (Nat.zero_le k.val)
      change T.singularValues 0 = r - 1 at h; linarith)
  have hmin : T.singularValues (n - 1) = r - 1 := by
    obtain ⟨k, hk⟩ := hrange.ge ⟨iNeg, rfl⟩
    dsimp only at hk
    have hx : T.singularValues k = r - 1 := (sq_eq_sq₀ (T.singularValues_nonneg _) (by linarith)).mp
      (by rw [hNeg] at hk; linarith only [hk, show (-r + 1) ^ 2 = (r - 1) ^ 2 by ring])
    exact (heq lo).resolve_left (fun h ↦ by
      have hm := T.singularValues_antitone (show k.val ≤ n - 1 by omega)
      change T.singularValues (n - 1) = r + 1 at h; linarith)
  change (if T.singularValues (n - 1) = 0 then ⊤ else
    ENNReal.ofReal (T.singularValues 0 / T.singularValues (n - 1))) = _
  rw [hmin, hmax]
  by_cases h : r = 1
  · change (if r - 1 = 0 then ⊤ else _) = ENNReal.ofReal (r + 1) / ENNReal.ofReal (r - 1)
    norm_num [h, div_eq_mul_inv]
  · have hpos : 0 < r - 1 := sub_pos.mpr (lt_of_le_of_ne hr (Ne.symm h))
    rw [ite_eq_right (sub_ne_zero.mpr h), ENNReal.ofReal_div_of_pos hpos]

end Matrix.SignConditionNumber
