/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Contraction of oscillation under uniformly positive row-stochastic matrices

For a row-stochastic matrix `P` whose entries are all at least `ρ`, every entry of `P *ᵥ u` is
within `(1 - ρ) * max u + ρ * min u` and `(1 - ρ) * min u + ρ * max u`, so the oscillation
`max - min` shrinks by the factor `1 - 2ρ`. Iterating along a sequence of such matrices gives
geometric convergence of `u t` to consensus (constant vectors).

## Main results

* `Matrix.oscillation_mulVec_le_of_mem_rowStochastic`: the one-step contraction.
* `Matrix.oscillation_le_of_mem_rowStochastic`: the geometric bound and convergence along a
  sequence of matrices.
-/

@[expose] public section

open Finset

namespace Matrix

/-- **One-step contraction.** If `P` is row-stochastic with all entries at least `ρ`, the
oscillation `max - min` of `P *ᵥ u` is at most `(1 - 2ρ)` times the oscillation of `u`. -/
theorem oscillation_mulVec_le_of_mem_rowStochastic {n : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (ρ : ℝ) (hρ : ∀ i j, ρ ≤ P i j) (u : Fin n → ℝ) :
    let M := Finset.univ.sup' Finset.univ_nonempty u
    let m := Finset.univ.inf' Finset.univ_nonempty u
    let M' := Finset.univ.sup' Finset.univ_nonempty (Matrix.mulVec P u)
    let m' := Finset.univ.inf' Finset.univ_nonempty (Matrix.mulVec P u)
    M' - m' ≤ (1 - 2 * ρ) * (M - m) := by
  dsimp
  let M := Finset.univ.sup' Finset.univ_nonempty u
  let m := Finset.univ.inf' Finset.univ_nonempty u
  obtain ⟨imax, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  obtain ⟨imin, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  have hallmin : ∀ j, m ≤ u j := fun j => Finset.inf'_le u (Finset.mem_univ j)
  have hallmax : ∀ j, u j ≤ M := fun j => Finset.le_sup' u (Finset.mem_univ j)
  have hupper : ∀ i, Matrix.mulVec P u i ≤ (1 - ρ) * M + ρ * m := by
    intro i
    calc
      Matrix.mulVec P u i = ∑ j, P i j * u j := rfl
      _ = P i imin * u imin + ∑ j ∈ Finset.univ.erase imin, P i j * u j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ imin)]
      _ ≤ P i imin * m + ∑ j ∈ Finset.univ.erase imin, P i j * M := by
        dsimp [m]
        rw [hmin]
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hallmax j)
          (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = P i imin * m + (1 - P i imin) * M := by
        have hs : ∑ j ∈ Finset.univ.erase imin, P i j = 1 - P i imin := by
          linarith [Finset.add_sum_erase Finset.univ (P i) (Finset.mem_univ imin),
            Matrix.sum_row_of_mem_rowStochastic hP i]
        rw [← Finset.sum_mul, hs]
      _ ≤ ρ * m + (1 - ρ) * M := by
        have hPm : P i imin ≤ 1 := Matrix.le_one_of_mem_rowStochastic hP
        nlinarith [hρ i imin, Finset.inf'_le u (Finset.mem_univ imax),
          Finset.le_sup' u (Finset.mem_univ imin), hmax, hmin]
      _ = (1 - ρ) * M + ρ * m := by ring
  have hlower : ∀ i, (1 - ρ) * m + ρ * M ≤ Matrix.mulVec P u i := by
    intro i
    calc
      (1 - ρ) * m + ρ * M = ρ * M + (1 - ρ) * m := by ring
      _ ≤ P i imax * M + (1 - P i imax) * m := by
        have hPM : P i imax ≤ 1 := Matrix.le_one_of_mem_rowStochastic hP
        nlinarith [hρ i imax, Finset.inf'_le u (Finset.mem_univ imax),
          Finset.le_sup' u (Finset.mem_univ imin), hmax, hmin]
      _ = P i imax * M + ∑ j ∈ Finset.univ.erase imax, P i j * m := by
        have hs : ∑ j ∈ Finset.univ.erase imax, P i j = 1 - P i imax := by
          linarith [Finset.add_sum_erase Finset.univ (P i) (Finset.mem_univ imax),
            Matrix.sum_row_of_mem_rowStochastic hP i]
        rw [← Finset.sum_mul, hs]
      _ ≤ P i imax * u imax + ∑ j ∈ Finset.univ.erase imax, P i j * u j := by
        dsimp [M]
        rw [hmax]
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hallmin j)
          (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = ∑ j, P i j * u j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]
      _ = Matrix.mulVec P u i := rfl
  apply le_trans (sub_le_sub
    ((Finset.sup'_le_iff Finset.univ_nonempty _).2 fun i _ => hupper i)
    ((Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ => hlower i))
  dsimp [M, m]
  ring_nf
  exact le_rfl

private lemma oscillation_nonneg {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty u -
      Finset.univ.inf' Finset.univ_nonempty u := by
  apply sub_nonneg.mpr
  obtain ⟨i, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  rw [hmin]
  exact Finset.le_sup' u (Finset.mem_univ i)

private lemma oscillation_iterate_le {n : ℕ} [NeZero n]
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, P t ∈ Matrix.rowStochastic ℝ (Fin n))
    (ρ : ℝ) (hρhalf : ρ ≤ 1 / 2)
    (hρ : ∀ t i j, ρ ≤ P t i j)
    (u : ℕ → Fin n → ℝ) (hu : ∀ t, u (t + 1) = Matrix.mulVec (P t) (u t)) :
    ∀ t, Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t) ≤
      (1 - 2 * ρ) ^ t *
        (Finset.univ.sup' Finset.univ_nonempty (u 0) -
          Finset.univ.inf' Finset.univ_nonempty (u 0)) := by
  intro t
  induction t with
  | zero => simp
  | succ t iht =>
      rw [hu t]
      calc
        Finset.univ.sup' Finset.univ_nonempty (Matrix.mulVec (P t) (u t)) -
            Finset.univ.inf' Finset.univ_nonempty (Matrix.mulVec (P t) (u t)) ≤
            (1 - 2 * ρ) * (Finset.univ.sup' Finset.univ_nonempty (u t) -
              Finset.univ.inf' Finset.univ_nonempty (u t)) :=
          oscillation_mulVec_le_of_mem_rowStochastic (P t) (hP t) ρ (hρ t) (u t)
        _ ≤ (1 - 2 * ρ) * ((1 - 2 * ρ) ^ t *
            (Finset.univ.sup' Finset.univ_nonempty (u 0) -
              Finset.univ.inf' Finset.univ_nonempty (u 0))) :=
          mul_le_mul_of_nonneg_left iht (by linarith)
        _ = (1 - 2 * ρ) ^ (t + 1) *
            (Finset.univ.sup' Finset.univ_nonempty (u 0) -
              Finset.univ.inf' Finset.univ_nonempty (u 0)) := by ring

private lemma exists_pow_lt {a ε : ℝ} (ha1 : a < 1) (hε : 0 < ε) :
    ∃ t : ℕ, a ^ t < ε := by
  by_cases ha : a = 0
  · exact ⟨1, by simpa [ha] using hε⟩
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hε ha1
  exact ⟨t, ht⟩

/-- **Contraction for row-stochastic products.** If every `P t` is row-stochastic with all entries
at least `ρ`, where `0 < ρ < 1 / 2`, and `u (t + 1) = P t *ᵥ u t`, then the oscillation
`max - min` of `u t` is at most `(1 - 2ρ) ^ t` times that of `u 0`, so it tends to zero; the
second conjunct alone gives, for each tolerance, a single time `T` with oscillation below it. -/
theorem oscillation_le_of_mem_rowStochastic {n : ℕ} [NeZero n]
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, P t ∈ Matrix.rowStochastic ℝ (Fin n))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρhalf : ρ < 1 / 2)
    (hρ : ∀ t i j, ρ ≤ P t i j)
    (u : ℕ → Fin n → ℝ) (hu : ∀ t, u (t + 1) = Matrix.mulVec (P t) (u t)) :
    (∀ t, Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t) ≤
      (1 - 2 * ρ) ^ t *
        (Finset.univ.sup' Finset.univ_nonempty (u 0) -
          Finset.univ.inf' Finset.univ_nonempty (u 0))) ∧
    ∀ ε > 0, ∃ T, Finset.univ.sup' Finset.univ_nonempty (u T) -
      Finset.univ.inf' Finset.univ_nonempty (u T) < ε := by
  have hcontract := oscillation_iterate_le P hP ρ hρhalf.le hρ u hu
  refine ⟨hcontract, ?_⟩
  intro ε hε
  let R := Finset.univ.sup' Finset.univ_nonempty (u 0) -
    Finset.univ.inf' Finset.univ_nonempty (u 0)
  have hR : 0 ≤ R := oscillation_nonneg (u 0)
  by_cases hR0 : R = 0
  · exact ⟨0, by simpa [R, hR0] using hε⟩
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  have ha0 : 0 ≤ 1 - 2 * ρ := by linarith
  have ha1 : 1 - 2 * ρ < 1 := by linarith
  obtain ⟨T, hT⟩ := exists_pow_lt ha1 (div_pos hε hRpos)
  refine ⟨T, lt_of_le_of_lt (hcontract T) ?_⟩
  rw [lt_div_iff₀ hRpos] at hT
  simpa [R] using hT

end Matrix
