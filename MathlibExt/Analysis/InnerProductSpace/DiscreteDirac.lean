/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpHolder
import MathlibExt.Analysis.InnerProductSpace.BilateralShift

/-!
# Eigenvalue enclosure for the discrete Dirac operator

We define the discrete Dirac operator with a uniformly bounded potential on
`ℓ²(ℤ, ℂ²)` and give the enclosure (1.9) for a summable sequence of potential
operator norms and a nonnegative mass.

The enclosure proof is copied from a prior formalization of
B. Cassano, O. O. Ibrogimov, D. Krejčiřík and F. Štampach's paper
*Location of eigenvalues of non-self-adjoint discrete Dirac operators*,
arXiv:1910.10710v1, Theorem 1
(`FormalizedPapers/FunctionalAnalysis/CassanoIbrogimovKrejcirikStampach2019/DiscreteDirac/EigenvalueEnclosure.lean`).
-/

public noncomputable section

open scoped BigOperators
open Filter Topology

namespace lp

private abbrev Fibre := EuclideanSpace ℂ (Fin 2)
private abbrev Sequence := lp (fun _ : ℤ ↦ Fibre) 2

private theorem memℓp_two_iff (ψ : ℤ → Fibre) :
    Memℓp ψ 2 ↔ Summable (fun n ↦ ‖ψ n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  have h : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h, Real.rpow_two]

private def coordinateMap (i j : Fin 2) : Fibre →L[ℂ] Fibre :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

/-- The discrete Dirac operator of real mass `m` on `ℓ²(ℤ, ℂ²)` with uniformly bounded potential
`V`. At site `n` it sends `ψ` to the vector with coordinates
`-m * ψ n 0 + ψ n 1 - ψ (n - 1) 1` and `ψ n 0 + m * ψ n 1 - ψ (n + 1) 0`, plus `V n (ψ n)`. -/
def discreteDirac (m : ℝ) (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    {C : ℝ} (hV : ∀ n, ‖V n‖ ≤ C) :
    lp (fun _ : ℤ ↦ EuclideanSpace ℂ (Fin 2)) 2 →L[ℂ] lp (fun _ : ℤ ↦ EuclideanSpace ℂ (Fin 2)) 2 :=
  let onsite := (-(m : ℂ)) • coordinateMap 0 0 + coordinateMap 0 1 + coordinateMap 1 0 +
    (m : ℂ) • coordinateMap 1 1
  mapCLM 2 (fun _ ↦ onsite) (norm_nonneg _) (fun _ ↦ le_rfl) -
    (mapCLM 2 (fun _ ↦ coordinateMap 0 1) (norm_nonneg _) (fun _ ↦ le_rfl)).comp bilateralShift -
    (mapCLM 2 (fun _ ↦ coordinateMap 1 0) (norm_nonneg _) (fun _ ↦ le_rfl)).comp (star bilateralShift) +
    mapCLM 2 V ((norm_nonneg _).trans (hV 0)) hV

/-- Coordinate `0` of the real-mass discrete Dirac operator on `ℓ²(ℤ, ℂ²)` with uniformly bounded
potential `V`. With `ψₙ = (aₙ, bₙ)`, the value at site `n` is
`-m * aₙ + bₙ - bₙ₋₁ + (Vₙ ψₙ)₀`, using the second coordinate at site `n - 1`. -/
theorem discreteDirac_apply_zero (m : ℝ)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) {C : ℝ}
    (hV : ∀ n, ‖V n‖ ≤ C) (ψ : lp (fun _ : ℤ ↦ EuclideanSpace ℂ (Fin 2)) 2) (n : ℤ) :
    discreteDirac m V hV ψ n 0 =
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 + (V n (ψ n)) 0 := by
  simp [discreteDirac, mapCLM_apply_coe, coordinateMap]

/-- Coordinate `1` of the real-mass discrete Dirac operator on `ℓ²(ℤ, ℂ²)` with uniformly bounded
potential `V`. With `ψₙ = (aₙ, bₙ)`, the value at site `n` is
`aₙ + m * bₙ - aₙ₊₁ + (Vₙ ψₙ)₁`, using the first coordinate at site `n + 1`. -/
theorem discreteDirac_apply_one (m : ℝ)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) {C : ℝ}
    (hV : ∀ n, ‖V n‖ ≤ C) (ψ : lp (fun _ : ℤ ↦ EuclideanSpace ℂ (Fin 2)) 2) (n : ℤ) :
    discreteDirac m V hV ψ n 1 =
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 + (V n (ψ n)) 1 := by
  simp [discreteDirac, mapCLM_apply_coe, coordinateMap]

/-- The coordinatewise point spectrum of the real-mass discrete Dirac expression on
`ℓ²(ℤ, ℂ²)`. Membership means there is a nonzero square-summable solution of `D ψ = z • ψ`,
where the two coordinates of `D ψ` at `n` are
`-m * ψ n 0 + ψ n 1 - ψ (n - 1) 1` and `ψ n 0 + m * ψ n 1 - ψ (n + 1) 0`, plus `V n (ψ n)`.
For uniformly bounded `V`, see `discreteDiracPointSpectrum_eq` for the continuous operator. -/
@[expose] def discreteDiracPointSpectrum (m : ℝ)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) : Set ℂ :=
  {z | ∃ ψ : ℤ → EuclideanSpace ℂ (Fin 2),
    Summable (fun n => ‖ψ n‖ ^ 2) ∧ ψ ≠ 0 ∧
    ∀ n : ℤ,
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 + (V n (ψ n)) 0 = z * ψ n 0 ∧
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 + (V n (ψ n)) 1 = z * ψ n 1}

/-- For uniformly bounded `V`, the coordinatewise point spectrum equals the set of eigenvalues
of the real-mass discrete Dirac operator on `ℓ²(ℤ, ℂ²)`. Its formula is given by
`discreteDirac_apply_zero` and `discreteDirac_apply_one`. -/
theorem discreteDiracPointSpectrum_eq (m : ℝ)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) {C : ℝ}
    (hV : ∀ n, ‖V n‖ ≤ C) :
    discreteDiracPointSpectrum m V =
      {z | Module.End.HasEigenvalue (discreteDirac m V hV).toLinearMap z} := by
  ext z
  constructor
  · rintro ⟨ψ, hs, hne, heq⟩
    let v : Sequence := ⟨ψ, (memℓp_two_iff ψ).2 hs⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply lp.ext
      funext n
      ext i
      fin_cases i
      · exact (discreteDirac_apply_zero m V hV v n).trans (heq n).1
      · exact (discreteDirac_apply_one m V hV v n).trans (heq n).2
    · intro h
      exact hne (congrArg (fun w : Sequence ↦ ⇑w) h)
  · intro hz
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hz
    have happ := hv.apply_eq_smul
    refine ⟨v, (memℓp_two_iff _).1 (lp.memℓp v), fun h ↦ hv.2 (lp.ext h), fun n ↦ ⟨?_, ?_⟩⟩
    · exact (discreteDirac_apply_zero m V hV v n).symm.trans (congrArg (fun w : Sequence ↦ w n 0) happ)
    · exact (discreteDirac_apply_one m V hV v n).symm.trans (congrArg (fun w : Sequence ↦ w n 1) happ)

private lemma unitDisc_root (c : ℂ) :
    ∃ k : ℂ, k ≠ 0 ∧ ‖k‖ ≤ 1 ∧ k + k⁻¹ = c := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4) (show 0 < 2 by norm_num)
  let t : ℂ := (c + s) / 2
  have ht : t * (c - t) = 1 := by
    calc
      t * (c - t) = (c ^ 2 - s ^ 2) / 4 := by dsimp [t]; ring
      _ = 1 := by rw [hs]; ring
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have htinv : t⁻¹ = c - t := by
    apply mul_left_cancel₀ ht0
    rw [mul_inv_cancel₀ ht0, ht]
  have htc : t + t⁻¹ = c := by rw [htinv]; ring
  by_cases h : ‖t‖ ≤ 1
  · exact ⟨t, ht0, h, htc⟩
  · refine ⟨t⁻¹, inv_ne_zero ht0, ?_, ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))
    · simpa [add_comm] using htc

private def radial (k : ℂ) (n : ℤ) : ℂ := k ^ n.natAbs

private lemma radial_neg (k : ℂ) (n : ℤ) : radial k (-n) = radial k n := by
  simp [radial]

private lemma radial_norm (k : ℂ) (hk : ‖k‖ ≤ 1) (n : ℤ) : ‖radial k n‖ ≤ 1 := by
  simpa [radial, norm_pow] using (pow_le_one₀ (n := n.natAbs) (norm_nonneg k) hk)

private lemma radial_nat (k : ℂ) (j : ℕ) : radial k (j : ℤ) = k ^ j := by
  simp [radial]

private lemma radial_step_pos (k : ℂ) (j : ℕ) :
    radial k ((j : ℤ) + 1) = radial k j * k := by
  rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]
  rw [radial_nat, radial_nat, pow_succ]

private lemma radial_recurrence (k : ℂ) (hk : k ≠ 0) (n : ℤ) :
    (k + k⁻¹) * radial k n - radial k (n + 1) - radial k (n - 1) =
      if n = 0 then k⁻¹ - k else 0 := by
  have hp (j : ℕ) :
      (k + k⁻¹) * radial k ((j : ℤ) + 1) -
        radial k (((j : ℤ) + 1) + 1) - radial k (((j : ℤ) + 1) - 1) = 0 := by
    rw [show ((j : ℤ) + 1) + 1 = ((j + 2 : ℕ) : ℤ) by omega,
      show ((j : ℤ) + 1) - 1 = (j : ℤ) by omega,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]
    simp only [radial_nat, pow_succ]
    field_simp
    ring
  cases n with
  | ofNat j =>
    cases j with
    | zero => simp [radial]
    | succ j =>
      change (k + k⁻¹) * radial k ((j + 1 : ℕ) : ℤ) -
        radial k (((j + 1 : ℕ) : ℤ) + 1) - radial k (((j + 1 : ℕ) : ℤ) - 1) =
          if ((j + 1 : ℕ) : ℤ) = 0 then k⁻¹ - k else 0
      simp only [Int.natCast_add, Int.natCast_one]
      rw [ite_eq_right (by omega)]
      exact hp j
  | negSucc j =>
    have e0 : Int.negSucc j = -((j : ℤ) + 1) := by omega
    have e1 : Int.negSucc j + 1 = -(((j : ℤ) + 1) - 1) := by omega
    have e2 : Int.negSucc j - 1 = -(((j : ℤ) + 1) + 1) := by omega
    rw [ite_eq_right (by omega), e1, e2, e0, radial_neg, radial_neg, radial_neg]
    linear_combination hp j

private lemma radial_diff_norm (k : ℂ) (hk : ‖k‖ ≤ 1) (n : ℤ) :
    ‖radial k n - radial k (n + 1)‖ ≤ ‖1 - k‖ := by
  cases n with
  | ofNat j =>
    change ‖radial k (j : ℤ) - radial k ((j : ℤ) + 1)‖ ≤ ‖1 - k‖
    rw [radial_step_pos, ← mul_one_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (radial_norm k hk j)
  | negSucc j =>
    rw [show Int.negSucc j = -((j : ℤ) + 1) by omega,
      show -((j : ℤ) + 1) + 1 = -(j : ℤ) by omega, radial_neg, radial_neg,
      radial_step_pos, ← mul_sub_one, norm_mul, norm_sub_rev k 1]
    exact mul_le_of_le_one_left (norm_nonneg _) (radial_norm k hk j)

private lemma radial_diff_norm_left (k : ℂ) (hk : ‖k‖ ≤ 1) (n : ℤ) :
    ‖radial k n - radial k (n - 1)‖ ≤ ‖1 - k‖ := by
  rw [norm_sub_rev]
  simpa only [sub_add_cancel] using radial_diff_norm k hk (n - 1)

private lemma root_norm_id (m : ℝ) (z k : ℂ) (hk : k ≠ 0)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2) :
    ‖1 - k‖ ^ 2 = ‖k‖ * (‖z - (m : ℂ)‖ * ‖z + (m : ℂ)‖) := by
  have hmul := congrArg (fun w : ℂ => k * w) heq
  rw [mul_add, mul_inv_cancel₀ hk] at hmul
  have hpoly : (1 - k) ^ 2 = -k * ((z - (m : ℂ)) * (z + (m : ℂ))) := by
    linear_combination hmul
  simpa only [norm_pow, norm_mul, _root_.norm_neg] using congrArg norm hpoly

private lemma root_gap_id (m : ℝ) (z k : ℂ) (hk : k ≠ 0)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2) :
    ‖k⁻¹ - k‖ ^ 2 = ‖z ^ 2 - (m : ℂ) ^ 2‖ * ‖z ^ 2 - (m : ℂ) ^ 2 - 4‖ := by
  have hz : z ^ 2 - (m : ℂ) ^ 2 = 2 - k - k⁻¹ := by linear_combination heq
  have hpoly : (k⁻¹ - k) ^ 2 =
      (z ^ 2 - (m : ℂ) ^ 2) * (z ^ 2 - (m : ℂ) ^ 2 - 4) := by
    rw [hz]
    field_simp [hk]
    ring
  simpa only [norm_pow, norm_mul] using congrArg norm hpoly

private lemma complex_row_bound (a b x y : ℂ) :
    ‖a * x + b * y‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have ht : ‖a * x + b * y‖ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by
    simpa only [norm_mul] using norm_add_le (a * x) (b * y)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  nlinarith [sq_nonneg (‖a‖ * ‖y‖ - ‖b‖ * ‖x‖)]

private lemma spinor_sq (x : EuclideanSpace ℂ (Fin 2)) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  simpa only [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x

private lemma spinor_matrix_bound (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖(!₂[a * x 0 + b * x 1, c * x 0 + d * x 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) * ‖x‖ ^ 2 := by
  rw [spinor_sq, spinor_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [complex_row_bound a b (x 0) (x 1), complex_row_bound c d (x 0) (x 1)]

private def greenNumerator (m : ℝ) (z k : ℂ) (n : ℤ) (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(z - (m : ℂ)) * radial k n * x 0 + (radial k n - radial k (n + 1)) * x 1,
    (radial k n - radial k (n - 1)) * x 0 + (z + (m : ℂ)) * radial k n * x 1]

private lemma greenNumerator_bound (m : ℝ) (z k : ℂ) (hk0 : k ≠ 0) (hk : ‖k‖ ≤ 1)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2) (n : ℤ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖greenNumerator m z k n x‖ ≤ (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) * ‖x‖ := by
  have ha : ‖(z - (m : ℂ)) * radial k n‖ ≤ ‖z - (m : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_norm k hk n)
  have hd : ‖(z + (m : ℂ)) * radial k n‖ ≤ ‖z + (m : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_norm k hk n)
  have hdiff : ‖1 - k‖ ^ 2 ≤ ‖z - (m : ℂ)‖ * ‖z + (m : ℂ)‖ := by
    rw [root_norm_id m z k hk0 heq]
    exact mul_le_of_le_one_left (by positivity) hk
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (radial_diff_norm k hk n)
  have hc := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (radial_diff_norm_left k hk n)
  have ha2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ha
  have hd2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hd
  have hcoef :
      ‖(z - (m : ℂ)) * radial k n‖ ^ 2 + ‖radial k n - radial k (n + 1)‖ ^ 2 +
        ‖radial k n - radial k (n - 1)‖ ^ 2 + ‖(z + (m : ℂ)) * radial k n‖ ^ 2 ≤
          (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) ^ 2 := by
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  calc
    ‖greenNumerator m z k n x‖ ^ 2 ≤
        (‖(z - (m : ℂ)) * radial k n‖ ^ 2 + ‖radial k n - radial k (n + 1)‖ ^ 2 +
          ‖radial k n - radial k (n - 1)‖ ^ 2 + ‖(z + (m : ℂ)) * radial k n‖ ^ 2) * ‖x‖ ^ 2 :=
      spinor_matrix_bound _ _ _ _ x
    _ ≤ (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = ((‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) * ‖x‖) ^ 2 := by ring

private lemma square_summable_tends_zero {ψ : ℤ → EuclideanSpace ℂ (Fin 2)}
    (hψ : Summable (fun n => ‖ψ n‖ ^ 2)) :
    Tendsto (fun n => ‖ψ n‖) cofinite (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hψ.tendsto_cofinite_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

private lemma coordinate_tends_zero {ψ : ℤ → EuclideanSpace ℂ (Fin 2)}
    (hψ : Tendsto (fun n => ‖ψ n‖) cofinite (𝓝 0)) (i : Fin 2) :
    Tendsto (fun n => ψ n i) cofinite (𝓝 0) := by
  exact squeeze_zero_norm (fun n => PiLp.norm_apply_le (ψ n) i) hψ

private lemma bounded_mul_tends_zero {g u : ℤ → ℂ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hu : Tendsto u cofinite (𝓝 0)) :
    Tendsto (fun n => g n * u n) cofinite (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n => ‖u n‖)
  · intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg n)
  · simpa only [_root_.norm_zero] using hu.norm

private lemma shift_tends_zero {u : ℤ → ℂ} (hu : Tendsto u cofinite (𝓝 0)) (j : ℤ) :
    Tendsto (fun n => u (n + j)) cofinite (𝓝 0) := by
  exact hu.comp (Equiv.addRight j).injective.tendsto_cofinite

private lemma telescoping_int {f w : ℤ → ℂ} (hf : Summable f)
    (hw : Tendsto w cofinite (𝓝 0)) (heq : ∀ j, f j = w (j + 1) - w j) :
    ∑' j, f j = 0 := by
  have hp : HasSum (fun n : ℕ => f n) (-w 0) := by
    have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.natCast_inj.mp h
    apply (hf.comp_injective hi).hasSum_iff_tendsto_nat.2
    have hw' : Tendsto (fun n : ℕ => w n) atTop (𝓝 0) :=
      (hw.comp hi.tendsto_cofinite).mono_left atTop_le_cofinite
    have e (n : ℕ) : (∑ j ∈ Finset.range n, f (j : ℤ)) = w n - w 0 := by
      simp only [heq, ← Int.natCast_add, ← Int.natCast_one]
      exact Finset.sum_range_sub (fun j : ℕ => w j) n
    simp only [Function.comp_def, e]
    simpa only [zero_sub] using hw'.sub_const (w 0)
  have hn : HasSum (fun n : ℕ => f (-(n + 1 : ℤ))) (w 0) := by
    have hinj : Function.Injective (fun n : ℕ => -(n + 1 : ℤ)) := by
      intro a b h
      exact Int.natCast_inj.mp (add_right_cancel (neg_injective h))
    apply (hf.comp_injective hinj).hasSum_iff_tendsto_nat.2
    have hw' : Tendsto (fun n : ℕ => w (-(n : ℤ))) atTop (𝓝 0) := by
      have hi : Function.Injective (fun n : ℕ => -(n : ℤ)) := by
        intro a b h
        exact Int.natCast_inj.mp (neg_injective h)
      exact (hw.comp hi.tendsto_cofinite).mono_left atTop_le_cofinite
    have e (n : ℕ) : (∑ j ∈ Finset.range n, f (-(j + 1 : ℤ))) = w 0 - w (-n) := by
      simp only [heq, show ∀ j : ℕ, -(j + 1 : ℤ) + 1 = -(j : ℤ) by intro; omega]
      simpa only [Int.natCast_add, Int.natCast_one, Int.natCast_zero, neg_zero]
        using Finset.sum_range_sub' (fun j : ℕ => w (-j)) n
    simp only [Function.comp_def, e]
    simpa only [sub_zero] using (tendsto_const_nhds (x := w 0)).sub hw'
  have h := hp.of_nat_of_neg_add_one hn
  simpa using h.tsum_eq

private lemma scalar_green_identity (k : ℂ) (hk0 : k ≠ 0) (hk : ‖k‖ ≤ 1)
    (u : ℤ → ℂ) (hu : Tendsto u cofinite (𝓝 0)) (p : ℤ → ℂ)
    (hp : Summable p) (hpu : ∀ j, p j =
      (k + k⁻¹) * u j - u (j + 1) - u (j - 1)) (n : ℤ) :
    ∑' j, radial k (j - n) * p j = (k⁻¹ - k) * u n := by
  let g : ℤ → ℂ := fun j => radial k (j - n)
  let w : ℤ → ℂ := fun j => g j * u (j - 1) - g (j - 1) * u j
  have hg : ∀ j, ‖g j‖ ≤ 1 := fun j => radial_norm k hk (j - n)
  have hw : Tendsto w cofinite (𝓝 0) := by
    have h1 := bounded_mul_tends_zero hg (shift_tends_zero hu (-1))
    have h2 := bounded_mul_tends_zero (fun j => hg (j - 1)) hu
    simpa only [w, sub_eq_add_neg, neg_zero, add_zero] using h1.sub h2
  have hsum : Summable (fun j => g j * p j) := by
    apply hp.norm.of_norm_bounded
    intro j
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg j)
  have hdelta : Summable (fun j : ℤ => if j = n then (k⁻¹ - k) * u n else 0) :=
    (hasSum_ite_eq n _).summable
  have heq (j : ℤ) :
      g j * p j - (if j = n then (k⁻¹ - k) * u n else 0) = w (j + 1) - w j := by
    have hr := radial_recurrence k hk0 (j - n)
    have hs : (k + k⁻¹) * g j - g (j + 1) - g (j - 1) =
        if j = n then k⁻¹ - k else 0 := by
      simpa only [g, show j + 1 - n = (j - n) + 1 by omega,
        show j - 1 - n = (j - n) - 1 by omega, sub_eq_zero] using hr
    dsimp [w]
    rw [hpu, show j + 1 - 1 = j by omega]
    by_cases hj : j = n
    · subst j
      simp only [ite_true] at hs ⊢
      linear_combination u n * hs
    · simp only [ite_eq_right hj] at hs ⊢
      linear_combination u j * hs
  have ht := telescoping_int (hsum.sub hdelta) hw heq
  rw [hsum.tsum_sub hdelta, tsum_ite_eq] at ht
  exact sub_eq_zero.mp ht

private lemma radial_convolution_shift (k : ℂ) (f : ℤ → ℂ) (n a : ℤ) :
    ∑' j : ℤ, radial k (j - n) * f (j + a) =
      ∑' j : ℤ, radial k (j - a - n) * f j := by
  have h := (Equiv.addRight a).tsum_eq (fun j : ℤ => radial k (j - a - n) * f j)
  change (∑' j : ℤ, radial k (j + a - a - n) * f (j + a)) = _ at h
  simpa only [add_sub_cancel_right] using h

private lemma summable_shift {f : ℤ → ℂ} (hf : Summable f) (a : ℤ) :
    Summable (fun j => f (j + a)) := by
  exact hf.comp_injective (Equiv.addRight a).injective

private lemma summable_radial_mul (k : ℂ) (hk : ‖k‖ ≤ 1) {f : ℤ → ℂ}
    (hf : Summable f) (b : ℤ → ℤ) : Summable (fun j => radial k (b j) * f j) := by
  apply hf.norm.of_norm_bounded
  intro j
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (radial_norm k hk (b j))

private lemma radial_pair_convolution (k a : ℂ) (hk : ‖k‖ ≤ 1)
    (f g : ℤ → ℂ) (hf : Summable f) (hg : Summable g) (n s : ℤ) :
    (∑' j : ℤ, (a * radial k (j - n) * f j +
      (radial k (j - n) - radial k (j - s - n)) * g j)) =
    ∑' j : ℤ, radial k (j - n) * (a * f j + g j - g (j + s)) := by
  have h1 := (summable_radial_mul k hk hf (fun j => j - n)).mul_left a
  have h2 := summable_radial_mul k hk hg (fun j => j - n)
  have h3 := summable_radial_mul k hk hg (fun j => j - s - n)
  have h4 := summable_radial_mul k hk (summable_shift hg s) (fun j => j - n)
  have el (j : ℤ) : a * radial k (j - n) * f j +
      (radial k (j - n) - radial k (j - s - n)) * g j =
      (a * (radial k (j - n) * f j) + radial k (j - n) * g j) -
        radial k (j - s - n) * g j := by ring
  have er (j : ℤ) : radial k (j - n) * (a * f j + g j - g (j + s)) =
      (a * (radial k (j - n) * f j) + radial k (j - n) * g j) -
        radial k (j - n) * g (j + s) := by ring
  rw [tsum_congr el, tsum_congr er]
  rw [(h1.add h2).tsum_sub h3, (h1.add h2).tsum_sub h4,
    radial_convolution_shift k g n s]

private lemma dirac_recurrence_zero (m : ℝ) (z k : ℂ)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2)
    (ψ f : ℤ → EuclideanSpace ℂ (Fin 2))
    (hf : ∀ n : ℤ,
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 - z * ψ n 0 = f n 0 ∧
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 - z * ψ n 1 = f n 1) (j : ℤ) :
    (z - (m : ℂ)) * f j 0 + f j 1 - f (j - 1) 1 =
      (k + k⁻¹) * ψ j 0 - ψ (j + 1) 0 - ψ (j - 1) 0 := by
  have h0 := (hf j).1
  have h1 := (hf j).2
  have h2 := (hf (j - 1)).2
  rw [sub_add_cancel] at h2
  linear_combination -(z - (m : ℂ)) * h0 - h1 + h2 - ψ j 0 * heq

private lemma dirac_recurrence_one (m : ℝ) (z k : ℂ)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2)
    (ψ f : ℤ → EuclideanSpace ℂ (Fin 2))
    (hf : ∀ n : ℤ,
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 - z * ψ n 0 = f n 0 ∧
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 - z * ψ n 1 = f n 1) (j : ℤ) :
    (z + (m : ℂ)) * f j 1 + f j 0 - f (j + 1) 0 =
      (k + k⁻¹) * ψ j 1 - ψ (j + 1) 1 - ψ (j - 1) 1 := by
  have h0 := (hf j).1
  have h1 := (hf j).2
  have h2 := (hf (j + 1)).1
  rw [add_sub_cancel_right] at h2
  linear_combination -h0 - (z + (m : ℂ)) * h1 + h2 - ψ j 1 * heq

private lemma dirac_green_identity (m : ℝ) (z k : ℂ) (hk0 : k ≠ 0) (hk : ‖k‖ ≤ 1)
    (heq : k + k⁻¹ = (m : ℂ) ^ 2 + 2 - z ^ 2)
    (ψ f : ℤ → EuclideanSpace ℂ (Fin 2)) (hψ : Tendsto (fun j => ‖ψ j‖) cofinite (𝓝 0))
    (hsum : Summable (fun j => ‖f j‖))
    (hf : ∀ n : ℤ,
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 - z * ψ n 0 = f n 0 ∧
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 - z * ψ n 1 = f n 1) (n : ℤ) :
    ∑' j : ℤ, greenNumerator m z k (j - n) (f j) = (k⁻¹ - k) • ψ n := by
  have hf0 : Summable (fun j => f j 0) :=
    hsum.of_norm_bounded (fun j => PiLp.norm_apply_le (f j) 0)
  have hf1 : Summable (fun j => f j 1) :=
    hsum.of_norm_bounded (fun j => PiLp.norm_apply_le (f j) 1)
  have hg : Summable (fun j : ℤ => greenNumerator m z k (j - n) (f j)) :=
    (hsum.mul_left (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖)).of_norm_bounded
      (fun j => greenNumerator_bound m z k hk0 hk heq (j - n) (f j))
  have e0 := scalar_green_identity k hk0 hk (fun j => ψ j 0)
    (coordinate_tends_zero hψ 0)
    (fun j => (z - (m : ℂ)) * f j 0 + f j 1 - f (j - 1) 1)
    (((hf0.mul_left (z - (m : ℂ))).add hf1).sub (summable_shift hf1 (-1)))
    (dirac_recurrence_zero m z k heq ψ f hf) n
  have e1 := scalar_green_identity k hk0 hk (fun j => ψ j 1)
    (coordinate_tends_zero hψ 1)
    (fun j => (z + (m : ℂ)) * f j 1 + f j 0 - f (j + 1) 0)
    (((hf1.mul_left (z + (m : ℂ))).add hf0).sub (summable_shift hf0 1))
    (dirac_recurrence_one m z k heq ψ f hf) n
  have ec (i : Fin 2) :
      (∑' j : ℤ, greenNumerator m z k (j - n) (f j)) i =
        ∑' j : ℤ, (greenNumerator m z k (j - n) (f j)) i :=
    (EuclideanSpace.proj i).map_tsum hg
  ext i
  fin_cases i
  · rw [ec]
    change (∑' j : ℤ, ((z - (m : ℂ)) * radial k (j - n) * f j 0 +
      (radial k (j - n) - radial k (j - n + 1)) * f j 1)) = (k⁻¹ - k) * ψ n 0
    have h := radial_pair_convolution k (z - (m : ℂ)) hk
      (fun j => f j 0) (fun j => f j 1) hf0 hf1 n (-1)
    have es (j : ℤ) : j - -1 - n = j - n + 1 := by omega
    simp only [es, ← sub_eq_add_neg] at h
    exact h.trans e0
  · rw [ec]
    change (∑' j : ℤ, ((radial k (j - n) - radial k (j - n - 1)) * f j 0 +
      (z + (m : ℂ)) * radial k (j - n) * f j 1)) = (k⁻¹ - k) * ψ n 1
    have h := radial_pair_convolution k (z + (m : ℂ)) hk
      (fun j => f j 1) (fun j => f j 0) hf1 hf0 n 1
    have es (j : ℤ) : j - 1 - n = j - n - 1 := by omega
    simpa only [es, add_comm] using h.trans e1

/-- The enclosure (1.9) for the coordinatewise point spectrum of the discrete Dirac operator on
`ℓ²(ℤ, ℂ²)`, with nonnegative mass `m` and summable potential operator norms: every `z` in the
point spectrum satisfies
`|z² - m²| * |z² - m² - 4| ≤ (|z + m| + |z - m|)² * (∑ₙ ‖Vₙ‖)²`.
The two coordinate equations defining the operator are given in `discreteDiracPointSpectrum`. -/
theorem discreteDirac_eigenvalue_bound_of_mem_pointSpectrum (m : ℝ) (_hm : 0 ≤ m)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hV : Summable (fun n : ℤ => ‖V n‖)) :
    discreteDiracPointSpectrum m V ⊆
      {z : ℂ | ‖z ^ 2 - (m : ℂ) ^ 2‖ * ‖z ^ 2 - (m : ℂ) ^ 2 - 4‖ ≤
        (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) ^ 2 * (∑' n : ℤ, ‖V n‖) ^ 2} := by
  clear _hm
  intro z hz
  obtain ⟨ψ, hψsum, hψne, hψeq⟩ := hz
  have ht := square_summable_tends_zero hψsum
  have hb : BddAbove (Set.range (fun n => ‖ψ n‖)) := ht.bddAbove_range_of_cofinite
  let S : ℝ := sSup (Set.range (fun n => ‖ψ n‖))
  have hS (n : ℤ) : ‖ψ n‖ ≤ S := le_csSup hb ⟨n, rfl⟩
  have hSpos : 0 < S := by
    have he : ∃ n : ℤ, ψ n ≠ 0 := by
      by_contra! h
      apply hψne
      funext n
      exact h n
    obtain ⟨n, hn⟩ := he
    exact lt_of_lt_of_le (norm_pos_iff.mpr hn) (hS n)
  let Q : ℝ := ∑' n : ℤ, ‖V n‖
  let C : ℝ := ‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖
  have hQ : 0 ≤ Q := tsum_nonneg (fun n => norm_nonneg (V n))
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let f : ℤ → EuclideanSpace ℂ (Fin 2) := fun n => -(V n (ψ n))
  have hfbound (n : ℤ) : ‖f n‖ ≤ ‖V n‖ * S := by
    calc
      ‖f n‖ = ‖V n (ψ n)‖ := _root_.norm_neg _
      _ ≤ ‖V n‖ * ‖ψ n‖ := (V n).le_opNorm (ψ n)
      _ ≤ ‖V n‖ * S := mul_le_mul_of_nonneg_left (hS n) (norm_nonneg _)
  have hfsum : Summable (fun n => ‖f n‖) :=
    (hV.mul_right S).of_nonneg_of_le (fun n => norm_nonneg _) hfbound
  have hftotal : (∑' n : ℤ, ‖f n‖) ≤ Q * S := by
    calc
      (∑' n : ℤ, ‖f n‖) ≤ ∑' n : ℤ, ‖V n‖ * S :=
        hfsum.tsum_le_tsum hfbound (hV.mul_right S)
      _ = Q * S := hV.tsum_mul_right S
  obtain ⟨k, hk0, hk, heq⟩ := unitDisc_root ((m : ℂ) ^ 2 + 2 - z ^ 2)
  have heigen (n : ℤ) :
      -(m : ℂ) * ψ n 0 + ψ n 1 - ψ (n - 1) 1 - z * ψ n 0 = f n 0 ∧
      ψ n 0 + (m : ℂ) * ψ n 1 - ψ (n + 1) 0 - z * ψ n 1 = f n 1 := by
    have h0 := (hψeq n).1
    have h1 := (hψeq n).2
    change _ = -(V n (ψ n)) 0 ∧ _ = -(V n (ψ n)) 1
    constructor
    · linear_combination h0
    · linear_combination h1
  have hpoint (n : ℤ) : ‖k⁻¹ - k‖ * ‖ψ n‖ ≤ C * (Q * S) := by
    have hi := dirac_green_identity m z k hk0 hk heq ψ f ht hfsum heigen n
    have hg : Summable (fun j : ℤ => greenNumerator m z k (j - n) (f j)) :=
      (hfsum.mul_left C).of_norm_bounded
        (fun j => greenNumerator_bound m z k hk0 hk heq (j - n) (f j))
    have hn := hg.hasSum.norm_le_of_bounded (hfsum.hasSum.mul_left C)
      (fun j => greenNumerator_bound m z k hk0 hk heq (j - n) (f j))
    rw [hi, norm_smul] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hftotal hC)
  have hcoef : ‖k⁻¹ - k‖ ≤ C * Q := by
    by_cases hd : ‖k⁻¹ - k‖ = 0
    · rw [hd]
      exact mul_nonneg hC hQ
    · have hdpos : 0 < ‖k⁻¹ - k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hs : S ≤ C * (Q * S) / ‖k⁻¹ - k‖ := by
        apply csSup_le (Set.range_nonempty (fun n : ℤ => ‖ψ n‖))
        rintro y ⟨n, rfl⟩
        apply (le_div_iff₀ hdpos).2
        simpa only [mul_comm] using hpoint n
      have hs' := (le_div_iff₀ hdpos).1 hs
      exact le_of_mul_le_mul_right
        (by nlinarith [hs'] : ‖k⁻¹ - k‖ * S ≤ (C * Q) * S) hSpos
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hQ)).2 hcoef
  change ‖z ^ 2 - (m : ℂ) ^ 2‖ * ‖z ^ 2 - (m : ℂ) ^ 2 - 4‖ ≤ C ^ 2 * Q ^ 2
  rw [← root_gap_id m z k hk0 heq]
  simpa only [mul_pow] using hsq

/-- The enclosure (1.9) for an eigenvalue `z` of the discrete Dirac operator on `ℓ²(ℤ, ℂ²)`:
`|z² - m²| * |z² - m² - 4| ≤ (|z + m| + |z - m|)² * (∑ₙ ‖Vₙ‖)²`.
The mass `m` is nonnegative, `hBound` is a uniform bound on the potential operator norms,
and those norms are summable. The sitewise operator formula is given by
`discreteDirac_apply_zero` and `discreteDirac_apply_one`. -/
theorem discreteDirac_eigenvalue_bound_of_hasEigenvalue (m : ℝ) (hm : 0 ≤ m)
    (V : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hV : Summable (fun n ↦ ‖V n‖)) {C : ℝ} (hBound : ∀ n, ‖V n‖ ≤ C) {z : ℂ}
    (hz : Module.End.HasEigenvalue (discreteDirac m V hBound).toLinearMap z) :
    ‖z ^ 2 - (m : ℂ) ^ 2‖ * ‖z ^ 2 - (m : ℂ) ^ 2 - 4‖ ≤
      (‖z + (m : ℂ)‖ + ‖z - (m : ℂ)‖) ^ 2 * (∑' n : ℤ, ‖V n‖) ^ 2 := by
  apply discreteDirac_eigenvalue_bound_of_mem_pointSpectrum m hm V hV
  rw [discreteDiracPointSpectrum_eq m V hBound]
  exact hz

end lp
