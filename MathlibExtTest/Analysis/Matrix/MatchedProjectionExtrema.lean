/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.MatchedProjectionExtrema
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the matched projection of a complex idempotent

For the oblique projection `Q`, the unique nearest and farthest orthogonal projections have
squared Frobenius distances `5/16` and `45/16`. The orthogonal projection onto the range of
`Q` lies strictly between them at `9/16`.
-/

open Matrix Complex Matrix.IdempotentApproximation
open scoped Matrix.Norms.Frobenius

namespace MatchedProj.Examples

noncomputable section

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private def Q : Mat 2 := !![1, (3 / 4 : ℂ) * I; 0, 0]
private def E : Mat 2 := !![9 / 10, (3 / 10 : ℂ) * I; -(3 / 10 : ℂ) * I, 1 / 10]
private def R : Mat 2 := !![1, 0; 0, 0]
private def H : Mat 2 := Q + Qᴴ - 1

private lemma idempotent_Q : Q * Q = Q := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [Q, mul_apply, Fin.sum_univ_two]

example : ¬ Q.IsHermitian := by
  intro h
  have h01 := congrArg (fun A : Mat 2 ↦ (A 0 1).im) h.eq
  norm_num [Q, conjTranspose_apply, mul_im, div_re, normSq_apply] at h01

private lemma entries_H : H = !![1, (3 / 4 : ℂ) * I; -(3 / 4 : ℂ) * I, -1] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [H, Q, one_apply, conjTranspose_apply, star_def]

private lemma square_H : H * H = (25 / 16 : ℂ) • (1 : Mat 2) := by
  rw [entries_H]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [mul_apply, Fin.sum_univ_two, one_apply, Complex.ext_iff, mul_re, mul_im,
      div_re, div_im, normSq_apply]

private lemma interpolation_E : E = (1 / 2 : ℂ) • (1 + (4 / 5 : ℂ) • H) := by
  rw [entries_H]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [E, one_apply, Complex.ext_iff, mul_re, mul_im, div_re, div_im, normSq_apply]

/-- The positive spectral indicator equals `(1 + 4x/5)/2` at both possible eigenvalues. -/
private lemma matched_Q : matchedProjection Q = E := by
  have h : H.IsHermitian := by
    simp only [IsHermitian, H, conjTranspose_sub, conjTranspose_add, conjTranspose_conjTranspose,
      conjTranspose_one, add_comm]
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let D : Mat 2 := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hD : U D = H := h.spectral_theorem.symm
  have hsq : D * D = (25 / 16 : ℂ) • (1 : Mat 2) := by
    apply U.injective
    change U (D * D) = U ((25 / 16 : ℂ) • (1 : Mat 2))
    rw [map_mul, map_smul, map_one, hD, square_H]
  have hev (i : Fin 2) : h.eigenvalues i = 5 / 4 ∨ h.eigenvalues i = -(5 / 4) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have he := congrArg (fun B : Mat 2 ↦ B i i) hsq
    simp [D] at he
    have hi := congrArg Complex.re he
    norm_num [Complex.mul_re, div_re, normSq_apply] at hi
    rw [pow_two, hi]
    norm_num
  let F : Mat 2 :=
    diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ if 0 < t then 1 else 0) ∘ h.eigenvalues)
  have hF : F = (1 / 2 : ℂ) • (1 + (4 / 5 : ℂ) • D) := by
    ext i j : 1
    by_cases hj : i = j
    · subst j
      rcases hev i with hi | hi <;> norm_num [F, D, Function.comp_def, hi]
    · simp [F, D, diagonal, hj]
  calc
    matchedProjection Q = U F := by unfold matchedProjection IsHermitian.cfc U F; rfl
    _ = E := by rw [hF, map_smul, map_add, map_one, map_smul, hD, ← interpolation_E]

-- An orthogonal projection with exactly the same range as the oblique one.
example : R.IsHermitian ∧ R * R = R := by
  constructor <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [R, conjTranspose_apply, mul_apply, Fin.sum_univ_two]

example : Set.range R.mulVec = Set.range Q.mulVec := by
  have hQR : Q * R = R := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Q, R, mul_apply, Fin.sum_univ_two]
  have hRQ : R * Q = Q := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Q, R, mul_apply, Fin.sum_univ_two]
  apply Set.Subset.antisymm <;> rintro _ ⟨v, rfl⟩
  · exact ⟨R *ᵥ v, by rw [mulVec_mulVec, hQR]⟩
  · exact ⟨Q *ᵥ v, by rw [mulVec_mulVec, hRQ]⟩

private lemma frobenius_sq (A : Mat 2) : ‖A‖ ^ 2 = ∑ i, ∑ j, normSq (A i j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Complex.sq_norm]

private lemma dist_E_sq : ‖E - Q‖ ^ 2 = 5 / 16 := by
  norm_num [frobenius_sq, Q, E, Fin.sum_univ_two, normSq_apply, mul_re, mul_im, div_re, div_im]

private lemma dist_one_sub_E_sq : ‖(1 - E) - Q‖ ^ 2 = 45 / 16 := by
  norm_num [frobenius_sq, Q, E, Fin.sum_univ_two, one_apply, normSq_apply, mul_re, mul_im,
    div_re, div_im]

private lemma dist_R_sq : ‖R - Q‖ ^ 2 = 9 / 16 := by
  norm_num [frobenius_sq, Q, R, Fin.sum_univ_two, normSq_apply, mul_re, mul_im, div_re, div_im]

example : ‖E - Q‖ ^ 2 < ‖R - Q‖ ^ 2 ∧ ‖R - Q‖ ^ 2 < ‖(1 - E) - Q‖ ^ 2 := by
  rw [dist_E_sq, dist_R_sq, dist_one_sub_E_sq]
  norm_num

private lemma matchedProjection_ne_rangeProjector : matchedProjection Q ≠ R := by
  rw [matched_Q]
  intro he
  have h := dist_E_sq
  rw [he, dist_R_sq] at h
  norm_num at h

-- Test projection properties and both sharp bounds of the public theorem.
example : E.IsHermitian ∧ E * E = E ∧ (1 - E).IsHermitian ∧ (1 - E) * (1 - E) = 1 - E := by
  obtain ⟨hh, hi, hh', hi', _⟩ := matchedProjection_extrema Q idempotent_Q
  rw [← matched_Q]
  exact ⟨hh, hi, hh', hi'⟩

example (P : Mat 2) (hP : P.IsHermitian) (hi : P * P = P) :
    (5 / 16 ≤ ‖P - Q‖ ^ 2 ∧ (‖P - Q‖ ^ 2 = 5 / 16 ↔ P = E)) ∧
    (‖P - Q‖ ^ 2 ≤ 45 / 16 ∧ (‖P - Q‖ ^ 2 = 45 / 16 ↔ P = 1 - E)) := by
  obtain ⟨_, _, _, _, hall⟩ := matchedProjection_extrema Q idempotent_Q
  obtain ⟨⟨hmin, hemin⟩, hmax, hemax⟩ := hall P hP hi
  rw [matched_Q] at hmin hemin hmax hemax
  rw [← dist_E_sq, ← dist_one_sub_E_sq]
  simpa only [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    using And.intro (And.intro hmin hemin) (And.intro hmax hemax)

-- A Hermitian idempotent is its own matched projection (in every dimension).
example {n : ℕ} (A : Mat n) (h : A.IsHermitian) (hi : A * A = A) : matchedProjection A = A := by
  obtain ⟨_, _, _, _, hall⟩ := matchedProjection_extrema A hi
  have hmin := (hall A h hi).1.1
  apply sub_eq_zero.mp
  simpa using hmin

example (A : Mat 0) : matchedProjection A = A := by
  ext i
  exact Fin.elim0 i

end

end MatchedProj.Examples
