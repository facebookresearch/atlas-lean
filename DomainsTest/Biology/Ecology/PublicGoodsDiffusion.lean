/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PublicGoodsDiffusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the public-goods diffusion equilibrium on a weighted graph

* **Two cells** joined by an edge of weight `1`. With only cell `0` cooperating, the stationary
  state is `((1 + λ) / (1 + 2λ), λ / (1 + 2λ))` for every `λ ≥ 0`, identified through the
  uniqueness of the stationary state, so `φ₀ = (1 + λ) / (1 + 2λ)` and `φ₁ = λ / (1 + 2λ)`. These
  satisfy `(1 + λ) φ₀ = 1 + λ φ₁`, and the limit theorems give `φ₀ → 1` and `φ₁ → 0` as `λ → 0`
  and `(1 + λ) / (1 + 2λ) → 1/2` as `λ → ∞`.
* **The page-level theorem.** `stationaryState_spec` applies to the two cells, whose weights
  have zero diagonal and are preserved by swapping the cells: it gives `φ₀ → 1/2` as `λ → ∞` and
  the same `φ₀` and `φ₁` at both cells.
* **The junk value.** On the same graph at `λ = -1/2`, outside the theorems' hypotheses, the
  stationary equations of the state with only cell `0` cooperating have no solution, and
  `stationaryState` is `0` there.
* **The triangle** with weight `1/2` on each edge. Its rotations preserve the weights and take any
  vertex to any other, so `φ₀` and `φ₁` are the same at every vertex; at `λ = 1`, `φ₀ = 3/5`.

Source: B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2
(2013), e01169, Eqs. (1) and (3).
-/

namespace DomainsTest.Biology.Ecology.PublicGoodsDiffusion

open Domains.Biology.Ecology.PublicGoodsDiffusion stationaryState Filter Topology

/-! ### Two cells -/

-- Two cells joined by an edge of weight `1`.
private def pair : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem pair_nonneg (i j : Fin 2) : 0 ≤ pair i j := by
  fin_cases i <;> fin_cases j <;> simp [pair]

private theorem pair_row (i : Fin 2) : ∑ j, pair i j = 1 := by
  fin_cases i <;> simp [pair, Fin.sum_univ_two]

private theorem pair_symm : pair.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem pair_connected : (SimpleGraph.fromRel fun i j => 0 < pair i j).Connected := by
  have h : (SimpleGraph.fromRel fun i j => 0 < pair i j) = ⊤ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.fromRel_adj, pair]
  rw [h]
  exact SimpleGraph.connected_top

private theorem pair_diag (i : Fin 2) : pair i i = 0 := by
  fin_cases i <;> simp [pair]

-- Swapping the two cells preserves the weights.
private theorem pair_transitive (i j : Fin 2) :
    ∃ σ : Fin 2 ≃ Fin 2, (∀ a b, pair (σ a) (σ b) = pair a b) ∧ σ i = j := by
  refine ⟨Equiv.addRight (j - i), fun a b => ?_, by simp⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [pair]

-- The stationary state with only cell `0` cooperating, from the definitions: the candidate solves
-- the stationary equations, which have exactly one solution.
private theorem pair_stationaryState {lam : ℝ} (hlam : 0 ≤ lam) :
    stationaryState pair lam (Pi.single 0 1) =
      ![(1 + lam) / (1 + 2 * lam), lam / (1 + 2 * lam)] := by
  have h2 : 1 + 2 * lam ≠ 0 := by positivity
  symm
  rw [← rate_eq_zero_iff_eq_stationaryState pair_nonneg pair_row hlam, rate_eq_zero_iff]
  intro i
  fin_cases i
  · simp [pair, Fin.sum_univ_two]
    field_simp
    ring
  · simp [pair, Fin.sum_univ_two]
    field_simp

private theorem pair_retentionSelf {lam : ℝ} (hlam : 0 ≤ lam) :
    retentionSelf pair lam 0 = (1 + lam) / (1 + 2 * lam) := by
  simp [retentionSelf, pair_stationaryState hlam]

private theorem pair_retentionNeighbour {lam : ℝ} (hlam : 0 ≤ lam) :
    retentionNeighbour pair lam 0 = lam / (1 + 2 * lam) := by
  rw [retentionNeighbour, pair_stationaryState hlam]
  simp [pair, Fin.sum_univ_two]

-- The identity `(1 + λ) φ₀ = 1 + λ φ₁`, checked on the values and from the theorem.
example {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) * ((1 + lam) / (1 + 2 * lam)) = 1 + lam * (lam / (1 + 2 * lam)) := by
  have h2 : 1 + 2 * lam ≠ 0 := by positivity
  field_simp
  ring

example {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) * retentionSelf pair lam 0 = 1 + lam * retentionNeighbour pair lam 0 :=
  one_add_mul_retentionSelf pair_nonneg pair_symm pair_row hlam 0

-- The limits as `λ → 0`: the producer keeps all of the good and its neighbour gets none.
example : Tendsto (fun lam => retentionSelf pair lam 0) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun lam => retentionNeighbour pair lam 0) (𝓝[>] 0) (𝓝 0) := by
  simpa [pair] using tendsto_retention_nhdsGT_zero pair_nonneg pair_row 0

-- The limit as `λ → ∞` of the explicit `φ₀ = (1 + λ) / (1 + 2λ)`, from the limit theorem: the good
-- is shared evenly by the two cells.
example : Tendsto (fun lam : ℝ => (1 + lam) / (1 + 2 * lam)) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_retention_atTop pair_nonneg pair_symm pair_row pair_connected 0).1
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with lam hlam
  exact pair_retentionSelf hlam

-- The theorem that states the page's results together applies to the two cells: all six of its
-- hypotheses hold. It gives the limit `1/2` of `φ₀` as `λ → ∞`, and `φ₀` and `φ₁` the same at both
-- cells.
example : Tendsto (fun lam => retentionSelf pair lam 0) atTop (𝓝 (1 / 2)) ∧
    ∀ lam : ℝ, 0 < lam → retentionSelf pair lam 1 = retentionSelf pair lam 0 ∧
      retentionNeighbour pair lam 1 = retentionNeighbour pair lam 0 := by
  have h := stationaryState_spec pair_nonneg pair_symm pair_diag pair_row pair_connected
    pair_transitive
  refine ⟨?_, fun lam hlam => (h.2.1 lam hlam 0 1).2⟩
  have hinf := (h.2.2 0).2.2.2.1
  rwa [Fintype.card_fin, Nat.cast_ofNat] at hinf

/-! ### The junk value -/

-- At `λ = -1/2` the stationary equations of the state with only cell `0` cooperating read
-- `ψ₀ + ψ₁ = 2` and `ψ₀ + ψ₁ = 0`, so they have no solution, and `stationaryState` is `0`.
example : stationaryState pair (-1 / 2) (Pi.single 0 1) = 0 := by
  have h : ¬∃! ψ, rate pair (-1 / 2) (Pi.single 0 1) ψ = 0 := by
    rintro ⟨ψ, hψ, -⟩
    rw [rate_eq_zero_iff] at hψ
    have h0 := hψ 0
    have h1 := hψ 1
    simp [pair, Fin.sum_univ_two] at h0 h1
    linarith
  rw [stationaryState, dite_eq_right h]

/-! ### The triangle -/

-- The triangle with weight `1/2` on each edge.
private noncomputable def triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 0 else 1 / 2

private theorem triangle_nonneg (i j : Fin 3) : 0 ≤ triangle i j := by
  unfold triangle
  split_ifs <;> norm_num

private theorem triangle_row (i : Fin 3) : ∑ j, triangle i j = 1 := by
  fin_cases i <;> simp [triangle, Fin.sum_univ_three] <;> norm_num

-- The rotations of the triangle preserve the weights and take any vertex to any other.
private theorem triangle_transitive (i j : Fin 3) :
    ∃ σ : Fin 3 ≃ Fin 3, (∀ a b, triangle (σ a) (σ b) = triangle a b) ∧ σ i = j :=
  ⟨Equiv.addRight (j - i), fun a b => by simp [triangle], by simp⟩

-- With only vertex `0` cooperating at `λ = 1`, the stationary state is `(3/5, 1/5, 1/5)`.
private theorem triangle_stationaryState :
    stationaryState triangle 1 (Pi.single 0 1) = ![3 / 5, 1 / 5, 1 / 5] := by
  symm
  rw [← rate_eq_zero_iff_eq_stationaryState triangle_nonneg triangle_row zero_le_one,
    rate_eq_zero_iff]
  intro i
  fin_cases i <;> simp [triangle, Fin.sum_univ_three] <;> norm_num

-- `φ₀ = 3/5` at vertex `0`, hence at every vertex.
example (i : Fin 3) : retentionSelf triangle 1 i = 3 / 5 := by
  rw [(retention_eq_of_transitive triangle_nonneg triangle_row zero_le_one triangle_transitive
    i 0).1]
  simp [retentionSelf, triangle_stationaryState]

end DomainsTest.Biology.Ecology.PublicGoodsDiffusion
