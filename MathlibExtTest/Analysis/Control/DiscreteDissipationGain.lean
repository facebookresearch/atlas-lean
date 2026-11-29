/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.DiscreteDissipationGain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! # Boundary cases for discrete-time dissipation and sharp gain -/

open Matrix WithLp ControlTheory.StateSpaceCoeffs
open scoped BigOperators lp

namespace DiscreteDissipationGainTest

-- A normal importer can use a literal four-block LMI to prove the coordinate-sum theorem,
-- including both endpoint terms for arbitrary dimensions, initial states and horizons.
private theorem literalBlockLMI {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (u : ℕ → m → ℝ) (x₀ : n → ℝ) (N : ℕ)
    (hM : (-fromBlocks (Aᵀ * P * A - P + Cᵀ * C) (Aᵀ * P * B + Cᵀ * D)
      (Bᵀ * P * A + Dᵀ * C) (Bᵀ * P * B + Dᵀ * D - γ ^ 2 • 1)).PosSemidef) :
    let s := ofMatrix A B C D
    ∑ k ∈ Finset.range N, ∑ i, (s.dtOutput u x₀ k i) ^ 2 ≤
      γ ^ 2 * ∑ k ∈ Finset.range N, ∑ j, (u k j) ^ 2 + x₀ ⬝ᵥ (P *ᵥ x₀) -
        s.dtTraj u x₀ N ⬝ᵥ (P *ᵥ s.dtTraj u x₀ N) := by
  simpa only [EuclideanSpace.real_norm_sq_eq] using
    discrete_time_dissipation_inequality hM u x₀ N

-- The Hilbert energy is not the ambient function-space sup norm in dimension two.
example : ‖toLp 2 (fun _ : Fin 2 => (1 : ℝ))‖ ^ 2 = 2 ∧
    ‖(fun _ : Fin 2 => (1 : ℝ))‖ ^ 2 = 1 := by
  constructor
  · norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  · norm_num

local notation "F" => Fin 1

-- With unit initial state and no input, the first output is one; the terminal storage is
-- positive as well. Dropping *only* the initial storage makes the inequality false.
example : let u : ℕ → F → ℝ := 0
    let x₀ : F → ℝ := 1
    let x₁ := halfPoleSystem.dtTraj u x₀ 1
    ¬ (∑ k ∈ Finset.range 1, ‖toLp 2 (halfPoleSystem.dtOutput u x₀ k)‖ ^ 2 ≤
      4 * ∑ k ∈ Finset.range 1, ‖toLp 2 (u k)‖ ^ 2 - x₁ ⬝ᵥ ((2 : Matrix F F ℝ) *ᵥ x₁)) := by
  norm_num [halfPoleSystem, dtOutput, dtTraj, ofMatrix_A_apply, ofMatrix_B_apply,
    ofMatrix_C_apply, ofMatrix_D_apply, EuclideanSpace.real_norm_sq_eq, Matrix.mulVec,
    dotProduct, Matrix.ofNat_apply, Matrix.one_apply]

local notation "Z" => (0 : Matrix F F ℝ)
local notation "U" => ofMatrix (2 : Matrix F F ℝ) Z Z Z

-- Singular storage and zero gain permit an unobserved mode that doubles on every step.
private theorem unstableHiddenMode :
    (Z).PosSemidef ∧ (-(dissipationMatrix (2 : Matrix F F ℝ) Z Z Z Z 0)).PosSemidef ∧
    ∀ k : ℕ, (U).dtOutput 0 1 k = 0 ∧ (U).dtTraj 0 1 k 0 = (2 : ℝ) ^ k := by
  refine ⟨.zero, ?_, ?_⟩
  · simpa [dissipationMatrix] using
      (Matrix.PosSemidef.zero : (0 : Matrix (F ⊕ F) (F ⊕ F) ℝ).PosSemidef)
  · intro k
    constructor
    · simp [dtOutput_apply, ofMatrix_C_apply, ofMatrix_D_apply]
    · induction k with
      | zero => simp [dtTraj_zero]
      | succ k ih =>
        rw [dtTraj_succ, ofMatrix_A_apply, ofMatrix_B_apply, zero_mulVec, add_zero,
          Matrix.mulVec, dotProduct, Fin.sum_univ_one, ih, pow_succ]
        norm_num [Matrix.ofNat_apply, mul_comm]

-- A strictly smaller gain fails even if inputs are restricted to a finite block of ones;
-- test the infinite output sum and the raw input, not an internal response formula.
example : ∃ N : ℕ, 0 < N ∧
    let u : ℕ → F → ℝ := fun k _ => if k < N then 1 else 0
    Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) ∧
      (19 / 10 : ℝ) * Real.sqrt (∑' k, ‖toLp 2 (u k)‖ ^ 2) <
        Real.sqrt (∑' k, ‖toLp 2 (halfPoleSystem.dtOutput u 0 k)‖ ^ 2) := by
  obtain ⟨N, hN, hu, hratio⟩ := halfPole_unitBlock_exceeds (g := 19 / 10) (by norm_num)
    (by norm_num)
  refine ⟨N, hN, hu.summable, ?_⟩
  rw [hu.tsum_eq]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hN))).mp hratio

-- The infinite constant input is not the witness for the sharp ℓ² gain.
example : ¬ Summable (fun _ : ℕ => ‖toLp 2 (fun _ : F => (1 : ℝ))‖ ^ 2) := by
  intro h
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) := by simpa [EuclideanSpace.real_norm_sq_eq] using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

-- Mixed storage and feedthrough terms matter: with A=B=C=D=P=1, γ=1 and x=u=1,
-- the surplus is 6, so a zero/nonpositive certificate for these data is impossible.
example : let i : Matrix F F ℝ := 1
    ¬ (-(dissipationMatrix i i i i i 1)).PosSemidef := by
  dsimp only
  intro h
  have hv := h.dotProduct_mulVec_nonneg (Sum.elim (1 : F → ℝ) (1 : F → ℝ))
  rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg, dissipationMatrix_quadratic] at hv
  norm_num [EuclideanSpace.real_norm_sq_eq, dotProduct] at hv

-- At horizon zero the two storage terms cancel even for a nonzero initial state.
example (x : F → ℝ) (u : ℕ → F → ℝ) :
    (∑ k ∈ Finset.range 0, ‖toLp 2 (halfPoleSystem.dtOutput u x k)‖ ^ 2) =
      4 * ∑ k ∈ Finset.range 0, ‖toLp 2 (u k)‖ ^ 2 + x ⬝ᵥ ((2 : Matrix F F ℝ) *ᵥ x) -
        halfPoleSystem.dtTraj u x 0 ⬝ᵥ ((2 : Matrix F F ℝ) *ᵥ halfPoleSystem.dtTraj u x 0) := by
  simp [dtTraj_zero]

-- An ℓ² input is not required to have finite support. For example, the certificate also
-- applies to an arbitrary element of the actual Hilbert space of scalar sequences.
example (u : ℓ²(ℕ, EuclideanSpace ℝ F)) :
    ∃ y : ℓ²(ℕ, EuclideanSpace ℝ F),
      (∀ k, ofLp (y k) = halfPoleSystem.dtOutput (fun j => ofLp (u j)) 0 k) ∧
        ‖y‖ ≤ 2 * ‖u‖ := by
  exact discrete_time_hilbert_gain (.ofNat 2) (by norm_num) halfPole_certificate u

-- With no input coordinates, every zero-state finite-horizon output has zero energy.
-- The general projection infers both the realization and the gain from the certificate.
example {n p : Type*} [Fintype n] [Fintype p] {A P : Matrix n n ℝ} {C : Matrix p n ℝ}
    {γ : ℝ} (hP : P.PosSemidef) (hγ : 0 ≤ γ)
    (hM : (-(dissipationMatrix A (0 : Matrix n (Fin 0) ℝ) C 0 P γ)).PosSemidef) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖toLp 2 ((ofMatrix A (0 : Matrix n (Fin 0) ℝ) C 0).dtOutput 0 0 k)‖ ^ 2 =
      0 := by
  have h := (discrete_time_dissipation_gain_certificate.1 hP hγ hM).2.1 0 N
  exact le_antisymm (by simpa [EuclideanSpace.real_norm_sq_eq] using h)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- The scalar projection needs no arbitrary system, dimensions, or LMI witnesses. Its gain
-- supremum bounds every nonzero finite-energy input by the transfer modulus at frequency one.
example (u : ℕ → F → ℝ) (hu : Summable fun k => ‖toLp 2 (u k)‖ ^ 2)
    (hp : 0 < ∑' k, ‖toLp 2 (u k)‖ ^ 2) :
    Real.sqrt (∑' k, ‖toLp 2 (halfPoleSystem.dtOutput u 0 k)‖ ^ 2) /
      Real.sqrt (∑' k, ‖toLp 2 (u k)‖ ^ 2) ≤ ‖((1 : ℂ) - 1 / 2)⁻¹‖ := by
  obtain ⟨_, _, hgain, hone, _⟩ := discrete_time_dissipation_gain_certificate.{0, 0, 0}.2
  rw [hone]
  exact hgain.1 ⟨u, hu, hp, rfl⟩

end DiscreteDissipationGainTest
