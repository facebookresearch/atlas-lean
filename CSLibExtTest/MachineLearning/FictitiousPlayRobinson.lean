/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FictitiousPlayRobinson

/-! # Tests for fictitious play from zero scores and Robinson's play rules -/

open Finset Filter Topology
open MathlibExt.GameTheory.FictitiousPlay
open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue)
open Cslib.MachineLearning.FollowTheLeader

namespace CSLibExtTest.MachineLearning.FictitiousPlayRobinson

/-- In the zero game every play ties, so any play is fictitious play from zero scores. -/
theorem isFictitiousPlay_zero (row : ℕ → Fin 2) (col : ℕ → Fin 3) :
    IsFictitiousPlay (0 : Matrix (Fin 2) (Fin 3) ℝ) row col :=
  fun _ => ⟨fun _ => by simp, fun _ => by simp⟩

/-- Non-vacuity: Robinson's limit along that play identifies the value of the zero game. -/
example : matrixGameValue (0 : Matrix (Fin 2) (Fin 3) ℝ) = 0 := by
  have h := (isFictitiousPlay_zero (fun _ => 0) (fun _ => 0)).tendsto_value.1
  have hz : (fun t : ℕ => univ.inf' ⟨(0 : Fin 3), mem_univ _⟩
      (cumLoss (fun s j => (0 : Matrix (Fin 2) (Fin 3) ℝ) ((fun _ => 0) s) j) t) / t) =
        fun _ => 0 := by
    funext t
    have : cumLoss (fun s j => (0 : Matrix (Fin 2) (Fin 3) ℝ) ((fun _ => 0) s) j) t = fun _ => 0 :=
      funext fun _ => by simp [cumLoss]
    rw [this]
    exact div_eq_zero_iff.2 (Or.inl (inf'_const _ _))
  rw [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The bridge in the other direction: if a play follows Robinson's play rules with its
zero-start scores, then the row player follows the leader for the losses `-A i (col s)`. -/
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m) (col : ℕ → Fin n)
    (h : IsRobinsonPlay A (cumLoss fun s j => A (row s) j) (cumLoss fun s i => A i (col s))
      row col) :
    IsFTL (fun s i => -A i (col s)) row :=
  ((isFictitiousPlay_iff A row col).1 ((isRobinsonPlay_iff_isFictitiousPlay A row col).1 h)).1

/-- A game with a dominant row: row `0` pays `(1, 2)`, row `1` pays `(0, 0)`. -/
noncomputable def D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]

/-- Both players always playing `0` is fictitious play in `D`: at `t = 0` all scores tie, and
afterwards row `0` has score `t ≥ 0` against `0`, and column `0` has score `t ≤ 2 t`. -/
theorem isFictitiousPlay_D : IsFictitiousPlay D (fun _ => 0) (fun _ => 0) := by
  intro t
  refine ⟨fun k => ?_, fun l => ?_⟩
  · fin_cases k <;> simp [D]
  · fin_cases l
    · simp [D]
    · simp [D, sum_const]; nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]

/-- The bridge pins the value of `D` through Robinson's limit: `matrixGameValue D = 1`. -/
example : matrixGameValue D = 1 := by
  have h := isFictitiousPlay_D.tendsto_value.1
  have hz : ∀ t : ℕ, 0 < t → univ.inf' ⟨(0 : Fin 2), mem_univ _⟩
      (cumLoss (fun s j => D ((fun _ => (0 : Fin 2)) s) j) t) / t = 1 := by
    intro t ht
    have h0 : cumLoss (fun s j => D ((fun _ => (0 : Fin 2)) s) j) t 0 = t := by
      simp [cumLoss, D]
    have h1 : cumLoss (fun s j => D ((fun _ => (0 : Fin 2)) s) j) t 1 = 2 * t := by
      simp [cumLoss, D, mul_comm]
    have hinf : univ.inf' ⟨(0 : Fin 2), mem_univ _⟩
        (cumLoss (fun s j => D ((fun _ => (0 : Fin 2)) s) j) t) = t := by
      refine le_antisymm (h0 ▸ inf'_le _ (mem_univ 0)) (le_inf' _ _ fun j _ => ?_)
      fin_cases j
      · simp [h0]
      · simp only [Fin.mk_one, h1]; have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
    rw [hinf, div_self (by exact_mod_cast ht.ne')]
  have hev : (fun t : ℕ => univ.inf' ⟨(0 : Fin 2), mem_univ _⟩
      (cumLoss (fun s j => D ((fun _ => (0 : Fin 2)) s) j) t) / t) =ᶠ[atTop] fun _ => 1 :=
    (eventually_gt_atTop 0).mono hz
  exact tendsto_nhds_unique (h.congr' hev) tendsto_const_nhds

/-- Negative control: always playing the dominated row `1` is not fictitious play; it fails at
`t = 1`, where row `0` has score `1` and row `1` has score `0`. -/
example : ¬ IsFictitiousPlay D (fun _ => 1) (fun _ => 0) := by
  intro h
  have := (h 1).1 0
  simp [D] at this
  linarith

/-- Negative control: the bridge needs zero initial scores. With row scores shifted by `(0, 5)`,
the play that always uses row `0` violates Robinson's best-row condition at `t = 0`. -/
example : ¬ IsRobinsonPlay D (cumLoss fun s j => D ((fun _ => (0 : Fin 2)) s) j)
    (fun t i => cumLoss (fun s i => D i ((fun _ => (0 : Fin 2)) s)) t i + ![0, 5] i)
    (fun _ => 0) (fun _ => 0) := by
  intro h
  have := h.row_best 0 1
  simp [cumLoss] at this
  linarith

end CSLibExtTest.MachineLearning.FictitiousPlayRobinson
