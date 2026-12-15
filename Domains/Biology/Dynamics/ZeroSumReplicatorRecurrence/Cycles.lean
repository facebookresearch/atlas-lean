/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
import Domains.Biology.Ecology.RockPaperScissorsClosedOrbits
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Periodic orbits of zero-sum replicator dynamics with three strategies

For an antisymmetric `3 × 3` matrix game with an interior Nash equilibrium, every solution of the
replicator equation from an interior point of the simplex is periodic. Up to swapping two
strategies, such a game is the zero game or a rock–paper–scissors game whose payoff matrix has
determinant `0`, whose interior orbits are closed.

## Main results

* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.periodic_of_antisymm_three`: Theorem 9.

## References

* V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory*, arXiv:1910.01334 (2019), Section 6 (Theorem 9).
-/

@[expose] public section

open Set Matrix
open MathlibExt.Biology.Dynamics.Replicator

namespace Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence

-- Relabelling the strategies by a permutation carries solutions of the replicator equation of a
-- matrix game to solutions for the relabelled matrix.
private theorem isSolution_comp_perm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsSolution (fun y => A *ᵥ y) x) (σ : Equiv.Perm (Fin n)) :
    IsSolution (fun y => A.submatrix σ σ *ᵥ y) fun t => x t ∘ σ := by
  have hmul : ∀ y : Fin n → ℝ, A.submatrix σ σ *ᵥ (y ∘ σ) = (A *ᵥ y) ∘ σ := fun y => by
    funext i
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ fun j => rfl
  have hmean : ∀ y : Fin n → ℝ, meanFitness (fun z => A.submatrix σ σ *ᵥ z) (y ∘ σ) =
      meanFitness (fun z => A *ᵥ z) y := fun y => by
    simp only [meanFitness, hmul, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ fun j => rfl
  refine ⟨fun i t ht => ?_⟩
  simp only [Function.comp_apply, hmul, hmean]
  exact hx.hasDerivAt (σ i) t ht

private theorem det_eq_zero_of_antisymm {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, A i j = -A j i) : A.det = 0 := by
  have h00 : A 0 0 = 0 := by linarith [hA 0 0]
  have h11 : A 1 1 = 0 := by linarith [hA 1 1]
  have h22 : A 2 2 = 0 := by linarith [hA 2 2]
  rw [det_fin_three, h00, h11, h22, hA 1 0, hA 2 0, hA 2 1]
  ring

-- An antisymmetric `3 × 3` matrix with entries `A 0 1 < 0`, `A 0 2 > 0` and `A 1 2 < 0` is a
-- rock–paper–scissors matrix.
private theorem eq_rpsMatrix {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, A i j = -A j i) :
    A = Domains.Biology.Ecology.RockPaperScissors.rpsMatrix ![A 0 2, -A 0 1, -A 1 2]
      ![-A 0 1, -A 1 2, A 0 2] := by
  have h00 : A 0 0 = 0 := by linarith [hA 0 0]
  have h11 : A 1 1 = 0 := by linarith [hA 1 1]
  have h22 : A 2 2 = 0 := by linarith [hA 2 2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Domains.Biology.Ecology.RockPaperScissors.rpsMatrix, h00, h11, h22, hA 1 0, hA 2 0,
      hA 2 1]

private theorem periodic_of_rps_orientation {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, A i j = -A j i) (h01 : A 0 1 < 0) (h02 : 0 < A 0 2) (h12 : A 1 2 < 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSolution (fun y => A *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i)
    (hx1 : ∑ i, x 0 i = 1) : ∃ T, 0 < T ∧ ∀ t, 0 ≤ t → x (t + T) = x t := by
  have hrps := eq_rpsMatrix hA
  refine Domains.Biology.Ecology.RockPaperScissors.periodic_of_det_eq_zero
    ![A 0 2, -A 0 1, -A 1 2] ![-A 0 1, -A 1 2, A 0 2] (fun i => ?_) (fun i => ?_) ?_ x
    (by rw [← hrps]; exact hx) ⟨hx0, hx1⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith
  · rw [← hrps]
    exact det_eq_zero_of_antisymm hA

/-- **Periodicity with three strategies (Theorem 9).** Let `A` be an antisymmetric `3 × 3`
matrix with an interior Nash equilibrium. Then every solution `x` of the replicator equation of
`A` from an interior point of the simplex is periodic: there is `T > 0` with `x (t + T) = x t`
for every `t ≥ 0`.

Source: derived here, for Theorem 9 of Boone and Piliouras (arXiv:1910.01334, Section 6), whose
proof goes through the Poincaré–Bendixson theorem; here the game is reduced, up to swapping two
strategies, to the zero game or to a rock–paper–scissors game with determinant `0`. -/
theorem periodic_of_antisymm_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, A i j = -A j i)
    (hnash : ∃ p, IsNash A p ∧ ∀ i, 0 < p i) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSolution (fun y => A *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i) (hx1 : ∑ i, x 0 i = 1) :
    ∃ T, 0 < T ∧ ∀ t, 0 ≤ t → x (t + T) = x t := by
  obtain ⟨p, hp, hpos⟩ := hnash
  have hAp : ∀ i, (A *ᵥ p) i = 0 := fun i => by
    have h := hp.mulVec_eq_of_pos hpos i
    have h0 : p ⬝ᵥ A *ᵥ p = 0 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      have hs : ∑ i, ∑ j, p i * (A i j * p j) = -∑ i, ∑ j, p i * (A i j * p j) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hA j i]; ring
      linarith
    rw [h, h0]
  have e0 := hAp 0
  have e1 := hAp 1
  have e2 := hAp 2
  have h00 : A 0 0 = 0 := by linarith [hA 0 0]
  have h11 : A 1 1 = 0 := by linarith [hA 1 1]
  have h22 : A 2 2 = 0 := by linarith [hA 2 2]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, h00, h11, h22, zero_mul, zero_add,
    add_zero] at e0 e1 e2
  rw [hA 1 0] at e1
  rw [hA 2 0, hA 2 1] at e2
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hp2 := hpos 2
  rcases lt_trichotomy (A 0 1) 0 with h01 | h01 | h01
  · -- rock–paper–scissors orientation
    have h02 : 0 < A 0 2 := by nlinarith
    have h12 : A 1 2 < 0 := by nlinarith
    exact periodic_of_rps_orientation hA h01 h02 h12 hx hx0 hx1
  · -- the zero game: every solution is constant
    have h02 : A 0 2 = 0 := by
      rcases mul_eq_zero.1 (show A 0 2 * p 2 = 0 by rw [h01] at e0; linarith) with h | h
      · exact h
      · exact absurd h hp2.ne'
    have h12 : A 1 2 = 0 := by
      rcases mul_eq_zero.1 (show A 1 2 * p 2 = 0 by rw [h01] at e1; linarith) with h | h
      · exact h
      · exact absurd h hp2.ne'
    have hzero : A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h01, h02, h12, hA 1 0, hA 2 0, hA 2 1]
    refine ⟨1, one_pos, fun t ht => ?_⟩
    have hconst : ∀ s, 0 ≤ s → x s = x 0 := by
      intro s hs
      funext i
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun r => x r i) 0 u := fun u hu => by
        have := hx.hasDerivAt i u hu.1
        simpa [hzero, meanFitness] using this
      have := constant_of_has_deriv_right_zero (f := fun r => x r i) (a := 0) (b := s)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) s ⟨hs, le_rfl⟩
      exact this
    rw [hconst (t + 1) (by linarith), hconst t ht]
  · -- the reverse orientation: swap strategies `1` and `2`
    have h02 : A 0 2 < 0 := by nlinarith
    have h12 : 0 < A 1 2 := by nlinarith
    set σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hA' : ∀ i j, A.submatrix σ σ i j = -A.submatrix σ σ j i := fun i j => hA _ _
    have hσ1 : σ 1 = 2 := Equiv.swap_apply_left 1 2
    have hσ2 : σ 2 = 1 := Equiv.swap_apply_right 1 2
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    obtain ⟨T, hT, hper⟩ := periodic_of_rps_orientation hA'
      (by simp only [submatrix_apply, hσ0, hσ1]; exact h02)
      (by simp only [submatrix_apply, hσ0, hσ2]; exact h01)
      (by simp only [submatrix_apply, hσ1, hσ2]; rw [hA 2 1]; linarith)
      (isSolution_comp_perm hx σ) (fun i => hx0 (σ i))
      (by simpa using (Fintype.sum_equiv σ (fun i => x 0 (σ i)) (fun i => x 0 i)
        fun i => rfl).trans hx1)
    refine ⟨T, hT, fun t ht => ?_⟩
    funext i
    have := congrFun (hper t ht) (σ i)
    simpa [σ, Function.comp_apply] using this

end Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence
