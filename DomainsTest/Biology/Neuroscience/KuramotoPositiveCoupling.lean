/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.KuramotoPositiveCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for positive coupling weights of phase-locked Kuramoto patterns

The main example is the triangle on the oscillators `0, 1, 2` with edges `e₀ = 0 → 1`,
`e₁ = 1 → 2` and `e₂ = 0 → 2`, natural frequencies `ω = (-1, 0, 1)` (mean `0`) and phase
differences `x_e = π/2`, so `sin x_e = 1`.

* The weights `(1/2, 1/2, 1/2)` and `(1, 1, 0)` both solve `B D(x) δ = ω̃`, and the coupling
  matrix of the weights `(1, 2, 3)` is computed entrywise.
* The obtuse-set condition applies to `S = {e₀, e₁}`: the columns `B_{e₀} = (-1, 1, 0)` and
  `B_{e₁} = (0, -1, 1)` have dot product `-1`, and `ω̃` has dot product `1` with both.
* The path `0 → 1 → 2` through `e₀, e₁` is a directed Hamiltonian path of `B̄ = B`, along which
  `ω` increases, so strictly positive weights exist.
* With `x_e = -π/2` every sine is `-1`, and no weights `δ ≥ 0` exist: the first coordinate of
  `B D(x) δ` is `δ₀ + δ₂ ≥ 0`, while `ω̃₀ = -1`. Nor do they with `x = 0`, where all sines vanish.
* A disconnected graph: one edge `0 → 1` on three oscillators, with `ω = (-1, 1, 0)`; the weight
  `1` works, and the obtuse-set condition gives it.
* Two oscillators joined by one edge, with `ω = (-1/2, 1/2)` and `x = π/6`: the weight `1` is
  phase-locking, and `t ↦ (0, π/6)` is a solution of the Kuramoto network. With `ω = (-1, 1)` and
  `x = π/2` the weight `1` is forced, and the correction `1` of the weights `0` is optimal.
-/

namespace DomainsTest.Biology.Neuroscience.KuramotoPositiveCoupling

open Domains.Biology.Neuroscience.KuramotoPositiveCoupling EndpointMapMultigraph Matrix
open Filter Topology

/-! ### The triangle -/

private def tl : Fin 3 → Fin 3 := ![0, 1, 0]

private def hd : Fin 3 → Fin 3 := ![1, 2, 2]

private def ω₃ : Fin 3 → ℝ := ![-1, 0, 1]

private theorem centered_ω₃ : centeredFrequencies ω₃ = ω₃ := by
  funext i
  fin_cases i <;> norm_num [centeredFrequencies, ω₃, Fin.sum_univ_three]

private theorem orientedIncidence_triangle (v e : Fin 3) :
    orientedIncidence hd tl v e =
      ![![-1, 0, -1], ![1, -1, 0], ![0, 1, 1]] v e := by
  rw [orientedIncidence_apply]
  fin_cases v <;> fin_cases e <;> simp [hd, tl]

private theorem phaseSine_half_pi (δ : Fin 3 → ℝ) :
    phaseSineMatrix (fun _ : Fin 3 => Real.pi / 2) *ᵥ δ = δ := by
  funext e
  simp [phaseSineMatrix, Real.sin_pi_div_two]

/-- With weights `(1, 2, 3)` on `e₀, e₁, e₂`, the coupling matrix of the triangle has
`A₀₁ = A₁₀ = 1`, `A₁₂ = 2`, `A₀₂ = 3` and `A₀₀ = 0`, and it is symmetric. -/
example : edgeCouplingMatrix hd tl ![1, 2, 3] 0 1 = 1 ∧
    edgeCouplingMatrix hd tl ![1, 2, 3] 1 0 = 1 ∧
    edgeCouplingMatrix hd tl ![1, 2, 3] 1 2 = 2 ∧
    edgeCouplingMatrix hd tl ![1, 2, 3] 0 2 = 3 ∧
    edgeCouplingMatrix hd tl ![1, 2, 3] 0 0 = 0 ∧
    (edgeCouplingMatrix hd tl ![1, 2, 3])ᵀ = edgeCouplingMatrix hd tl ![1, 2, 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, edgeCouplingMatrix_transpose _ _ _⟩ <;>
    simp [edgeCouplingMatrix, Fin.sum_univ_three, hd, tl]

/-- The weights `(1/2, 1/2, 1/2)` solve `B D(x) δ = ω̃` on the triangle. -/
example : orientedIncidence hd tl *ᵥ
      (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ ![1 / 2, 1 / 2, 1 / 2]) =
    centeredFrequencies ω₃ := by
  rw [phaseSine_half_pi, centered_ω₃]
  funext v
  fin_cases v <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orientedIncidence_triangle, ω₃]

/-- The weights `(1, 1, 0)` solve `B D(x) δ = ω̃` on the triangle. -/
example : orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ ![1, 1, 0]) =
    centeredFrequencies ω₃ := by
  rw [phaseSine_half_pi, centered_ω₃]
  funext v
  fin_cases v <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orientedIncidence_triangle, ω₃]

/-- The obtuse-set condition on `S = {e₀, e₁}` gives nonnegative weights vanishing on `e₂`. -/
example : ∃ δ : Fin 3 → ℝ, 0 ≤ δ ∧ δ 2 = 0 ∧
    orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ δ) =
      centeredFrequencies ω₃ := by
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  obtain ⟨-, -, -, -, -, δ, hδ, -, hoff, hsol⟩ := exists_nonneg_weights_of_obtuse
    (orientedIncidence hd tl) (fun _ => Real.pi / 2) (centeredFrequencies ω₃) {0, 1}
    (by
      intro e he e' he' hne _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | norm_num [hsin, dotProduct, Fin.sum_univ_three, orientedIncidence_triangle])
    (by
      intro e he
      rw [centered_ω₃]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        norm_num [hsin, dotProduct, Fin.sum_univ_three, orientedIncidence_triangle, ω₃])
    (by
      refine ⟨fun _ => 1, ?_⟩
      rw [Matrix.mulVecLin_apply, centered_ω₃]
      funext v
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, mul_one]
      rw [Finset.sum_coe_sort {0, 1} (fun e => orientedIncidence hd tl v e),
        Finset.sum_pair (by decide)]
      fin_cases v <;> norm_num [orientedIncidence_triangle, ω₃])
  exact ⟨δ, hδ, hoff 2 (by decide), hsol⟩

private theorem path_triangle :
    IsIncidenceHamiltonianPath (signedIncidenceMatrix (orientedIncidence hd tl)
      (fun _ => Real.pi / 2)) (Equiv.refl (Fin 3)) ![0, 1] := by
  intro i v
  simp only [signedIncidenceMatrix, Matrix.mul_diagonal, Real.sin_pi_div_two, Real.sign_one,
    mul_one, Equiv.refl_apply]
  fin_cases i <;> fin_cases v <;> simp [orientedIncidence_triangle]

/-- Along the Hamiltonian path `0 → 1 → 2` the projections are positive exactly because
`ω₀ < ω₁ < ω₂`. -/
example : ∀ i, 0 < (centeredFrequencies ω₃ ⬝ᵥ fun v => orientedIncidence hd tl v (![0, 1] i)) *
    Real.sin ((fun _ : Fin 3 => Real.pi / 2) (![0, 1] i)) := by
  intro i
  rw [hamiltonianPath_condition_iff _ _ _ path_triangle]
  fin_cases i <;> norm_num [ω₃]

/-- The Hamiltonian path `0 → 1 → 2` gives strictly positive weights on the triangle. -/
example : ∃ δ : Fin 3 → ℝ, (∀ e, 0 < δ e) ∧
    orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ δ) =
      centeredFrequencies ω₃ :=
  exists_pos_weights_of_hamiltonianPath hd tl _ ω₃ path_triangle fun i => by
    rw [hamiltonianPath_condition_iff _ _ _ path_triangle]
    fin_cases i <;> norm_num [ω₃]

/-- With every sine equal to `-1`, no weights `δ ≥ 0` exist. -/
example : ¬ ∃ δ : Fin 3 → ℝ, 0 ≤ δ ∧
    orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => -(Real.pi / 2)) *ᵥ δ) =
      centeredFrequencies ω₃ := by
  rintro ⟨δ, hδ, h⟩
  have h0 := congrFun h 0
  rw [centered_ω₃] at h0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, phaseSineMatrix,
    Matrix.diagonal_apply, Real.sin_neg, Real.sin_pi_div_two, orientedIncidence_triangle] at h0
  norm_num [ω₃] at h0
  have h₁ : 0 ≤ δ 0 := hδ 0
  have h₂ : 0 ≤ δ 2 := hδ 2
  linarith

/-- Equivalently, `ω̃` is not in the cone of the columns of `B̄`. -/
example : centeredFrequencies ω₃ ∉ PointedCone.hull ℝ (Set.range fun e v =>
    signedIncidenceMatrix (orientedIncidence hd tl) (fun _ => -(Real.pi / 2)) v e) := by
  rw [← exists_nonneg_weights_iff_mem_hull]
  rintro ⟨δ, hδ, h⟩
  have h0 := congrFun h 0
  rw [centered_ω₃] at h0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, phaseSineMatrix,
    Matrix.diagonal_apply, Real.sin_neg, Real.sin_pi_div_two, orientedIncidence_triangle] at h0
  norm_num [ω₃] at h0
  have h₁ : 0 ≤ δ 0 := hδ 0
  have h₂ : 0 ≤ δ 2 := hδ 2
  linarith

/-- Feasibility only depends on the signs of the sines: `x_e = π/6` works as `x_e = π/2` does. -/
example : ∃ δ : Fin 3 → ℝ, 0 ≤ δ ∧
    orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => Real.pi / 6) *ᵥ δ) =
      centeredFrequencies ω₃ := by
  refine (exists_nonneg_weights_iff_of_sign_eq _ _ (x := fun _ => Real.pi / 2) fun e => ?_).1
    ⟨![1, 1, 0], fun e => by fin_cases e <;> norm_num, ?_⟩
  · rw [Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.sign_one]
  · rw [phaseSine_half_pi, centered_ω₃]
    funext v
    fin_cases v <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orientedIncidence_triangle, ω₃]

/-- With all sines zero, no weights reach a nonzero target. -/
example : ¬ ∃ δ : Fin 3 → ℝ, 0 ≤ δ ∧
    orientedIncidence hd tl *ᵥ (phaseSineMatrix (fun _ => 0) *ᵥ δ) = centeredFrequencies ω₃ := by
  rintro ⟨δ, -, h⟩
  have h0 := congrFun h 0
  rw [centered_ω₃] at h0
  simp [phaseSineMatrix, ω₃] at h0

/-! ### A disconnected graph -/

/-- One edge `0 → 1` on three oscillators, with `ω = (-1, 1, 0)`: the obtuse-set condition on the
single edge gives weights `δ ≥ 0`, and the weight `1` works. -/
example : (∃ δ : Fin 1 → ℝ, 0 ≤ δ ∧
      orientedIncidence (![1] : Fin 1 → Fin 3) ![0] *ᵥ
        (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ δ) = centeredFrequencies ![-1, 1, 0]) ∧
    orientedIncidence (![1] : Fin 1 → Fin 3) ![0] *ᵥ
        (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ ![1]) = centeredFrequencies ![-1, 1, 0] := by
  have hcent : centeredFrequencies (![-1, 1, 0] : Fin 3 → ℝ) = ![-1, 1, 0] := by
    funext i
    fin_cases i <;> norm_num [centeredFrequencies, Fin.sum_univ_three]
  have hsol : orientedIncidence (![1] : Fin 1 → Fin 3) ![0] *ᵥ
      (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ ![1]) = centeredFrequencies ![-1, 1, 0] := by
    rw [hcent]
    funext v
    fin_cases v <;> simp [Matrix.mulVec, dotProduct, phaseSineMatrix,
      Real.sin_pi_div_two, orientedIncidence_apply]
  refine ⟨?_, hsol⟩
  obtain ⟨-, -, -, -, -, δ, hδ, -, -, h⟩ := exists_nonneg_weights_of_obtuse
    (orientedIncidence (![1] : Fin 1 → Fin 3) ![0]) (fun _ => Real.pi / 2)
    (centeredFrequencies ![-1, 1, 0]) Finset.univ
    (fun e _ e' _ hne => absurd (Subsingleton.elim e e') hne)
    (fun e _ => by
      fin_cases e
      rw [hcent]
      norm_num [dotProduct, Fin.sum_univ_three, orientedIncidence_apply, Real.sin_pi_div_two])
    ⟨fun _ => 1, by
      rw [← hsol]
      funext v
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id,
        mul_one, phaseSineMatrix, Real.sin_pi_div_two]
      rw [Finset.sum_coe_sort Finset.univ
        (fun e => orientedIncidence (![1] : Fin 1 → Fin 3) ![0] v e)]
      simp⟩
  exact ⟨δ, hδ, h⟩

/-! ### Two oscillators -/

/-- Two oscillators with `ω = (-1/2, 1/2)` and one edge of weight `1`: the constant phases
`(0, π/6)` solve the Kuramoto network, so by the forward direction they satisfy `B D(x) δ = ω̃` at
`x = π/6`, and the time averages of `cos(θ₁ - θ₀)` tend to `cos(π/6) = √3/2`. -/
example : orientedIncidence (![1] : Fin 1 → Fin 2) ![0] *ᵥ
      (phaseSineMatrix (fun _ => Real.pi / 6 - 0) *ᵥ ![1]) = centeredFrequencies ![-1 / 2, 1 / 2] ∧
    Tendsto (fun T : ℝ => (∫ _ in (0 : ℝ)..T, Real.cos (Real.pi / 6 - 0)) / T) atTop
      (𝓝 (√3 / 2)) := by
  have hfield : kuramotoNetworkField (edgeCouplingMatrix (![1] : Fin 1 → Fin 2) ![0] ![1])
      ![-1 / 2, 1 / 2] ![0, Real.pi / 6] = 0 := by
    funext i
    fin_cases i <;> norm_num [kuramotoNetworkField, edgeCouplingMatrix, Fin.sum_univ_two,
      Real.sin_pi_div_six, Real.sin_neg]
  obtain ⟨-, heq, havg⟩ := (kuramoto_phaseLocked (![1] : Fin 1 → Fin 2) ![0] ![1]
    ![-1 / 2, 1 / 2]).1 (fun _ => ![0, Real.pi / 6])
    (fun t => by rw [hfield]; exact hasDerivAt_const t _) (fun _ _ _ => rfl)
  refine ⟨by simpa using heq, ?_⟩
  have h := havg 0 1
  rw [← Real.cos_pi_div_six]
  simpa using h

/-- Two oscillators with `ω = (-1/2, 1/2)`, one edge of weight `1` and phases `(0, π/6)`: the
weight is phase-locking, so `t ↦ (0, π/6)` (rotating at the mean `0`) is a solution. -/
example (t : ℝ) : HasDerivAt (fun s i => ![0, Real.pi / 6] i +
      (∑ j, (![-1 / 2, 1 / 2] : Fin 2 → ℝ) j) / Fintype.card (Fin 2) * s)
    (kuramotoNetworkField (edgeCouplingMatrix (![1] : Fin 1 → Fin 2) ![0] ![1]) ![-1 / 2, 1 / 2]
      (fun i => ![0, Real.pi / 6] i +
        (∑ j, (![-1 / 2, 1 / 2] : Fin 2 → ℝ) j) / Fintype.card (Fin 2) * t)) t := by
  refine (kuramoto_phaseLocked (![1] : Fin 1 → Fin 2) ![0] ![1] ![-1 / 2, 1 / 2]).2 _ ?_ t
  funext v
  fin_cases v <;> norm_num [Matrix.mulVec, dotProduct, phaseSineMatrix, Matrix.mulVec_diagonal,
    orientedIncidence_apply, centeredFrequencies, Fin.sum_univ_two, Real.sin_pi_div_six]

/-- Two oscillators with `ω = (-1, 1)` and `x = π/2`: the path `0 → 1` gives a positive weight. -/
example : ∃ δ : Fin 1 → ℝ, (∀ e, 0 < δ e) ∧
    orientedIncidence (![1] : Fin 1 → Fin 2) ![0] *ᵥ
      (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ δ) = centeredFrequencies ![-1, 1] := by
  have hpath : IsIncidenceHamiltonianPath (signedIncidenceMatrix
      (orientedIncidence (![1] : Fin 1 → Fin 2) ![0]) (fun _ => Real.pi / 2))
      (Equiv.refl (Fin 2)) ![0] := by
    intro i v
    simp only [signedIncidenceMatrix, Matrix.mul_diagonal, Real.sin_pi_div_two, Real.sign_one,
      mul_one, Equiv.refl_apply, orientedIncidence_apply]
    fin_cases i
    fin_cases v <;> simp
  exact exists_pos_weights_of_hamiltonianPath _ _ _ _ hpath fun i => by
    rw [hamiltonianPath_condition_iff _ _ _ hpath]
    fin_cases i
    norm_num

/-- Two oscillators with `ω = (-1, 1)` and `x = π/2`: the correction `1` of the weights `0` is the
optimal one. -/
example : IsOptimalWeightCorrection (orientedIncidence (![1] : Fin 1 → Fin 2) ![0])
    (fun _ => Real.pi / 2) (centeredFrequencies ![-1, 1]) 0 1 := by
  have hcent : centeredFrequencies (![-1, 1] : Fin 2 → ℝ) = ![-1, 1] := by
    funext i
    fin_cases i <;> norm_num [centeredFrequencies, Fin.sum_univ_two]
  have hcoord : ∀ β : Fin 1 → ℝ, orientedIncidence (![1] : Fin 1 → Fin 2) ![0] *ᵥ
      (phaseSineMatrix (fun _ => Real.pi / 2) *ᵥ (0 + β)) = ![-1, 1] → β 0 = 1 := by
    intro β h
    have h0 := congrFun h 0
    simp [Matrix.mulVec, dotProduct, phaseSineMatrix,
      Real.sin_pi_div_two, orientedIncidence_apply] at h0
    linarith
  refine ⟨?_, fun e => by simp, fun β hβ _ => ?_⟩
  · rw [hcent]
    funext v
    fin_cases v <;> simp [Matrix.mulVec, dotProduct, phaseSineMatrix,
      Real.sin_pi_div_two, orientedIncidence_apply]
  · rw [hcent] at hβ
    simp [hcoord β hβ]

/-- The optimal correction exists and is unique there. -/
example : ∃! α, IsOptimalWeightCorrection (orientedIncidence (![1] : Fin 1 → Fin 2) ![0])
    (fun _ => Real.pi / 2) (centeredFrequencies ![-1, 1]) 0 α := by
  refine (existsUnique_isOptimalWeightCorrection _ _ _ 0).2.2.2.2 ?_
  refine (existsUnique_isOptimalWeightCorrection _ _ _ 0).2.2.2.1.1 ⟨1, ?_, fun e => by simp⟩
  funext v
  fin_cases v <;> norm_num [Matrix.mulVec, dotProduct, phaseSineMatrix, Matrix.mulVec_diagonal,
    Real.sin_pi_div_two, orientedIncidence_apply, centeredFrequencies, Fin.sum_univ_two]

end DomainsTest.Biology.Neuroscience.KuramotoPositiveCoupling
